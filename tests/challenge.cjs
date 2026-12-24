// Optional, offline. Supply PLAYWRIGHT and CHROME as for browser.cjs.
const {chromium} = require(process.env.PLAYWRIGHT||'playwright-core')
const path=require('node:path'), assert=require('node:assert/strict')
const fs=require('node:fs'),url=require('node:url')
const root=path.resolve(__dirname,'..')
const folder=process.argv[2]?path.resolve(process.argv[2]):root
const file=url.pathToFileURL(path.join(folder,'index.html')).href
;(async()=>{
 const b=await chromium.launch({executablePath:process.env.CHROME||'/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
   args:['--disable-background-networking','--disable-sync']})
 try{
  const errors=[]
  for (const width of [320,390,768,1024,1280]){
   const page=await b.newPage({offline:true,viewport:{width,height:884}})
   page.setDefaultTimeout(4000)
   page.on('pageerror',e=>errors.push(String(e)))
   page.on('request',r=>{if (r.url()!==file) errors.push(r.url())})
   await page.goto(file)
   const fits=async()=>assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),width+' overflow')
   await fits()
   if(process.env.OUT) await page.screenshot({path:path.join(process.env.OUT,'door-'+width+'.png')})
   for(const [name,a,c] of [['value',50,50],['half',100,100],['when',100,51]]){
    await page.selectOption('#setting',name)
    assert.deepEqual((await page.locator('#fixed, #adaptive').allTextContents()).map(Number),[a,c])
    assert.equal(await page.locator('#one i:not(.off)').count(),a)
    assert.equal(await page.locator('#two i:not(.off)').count(),c)
    await fits()
   }
   await page.click('a[href="#play"]')
   for(const i of [2,4,0]){
    await page.focus('[data-start="'+i+'"]')
    await page.keyboard.press('Enter')
    assert.equal(await page.locator('#histories').isVisible(),i===0)
    await fits()
   }
   assert.deepEqual(await page.locator('#histories strong').allTextContents(),['Peak 2 · first at 0','Peak 2 · first at 1'])
   if(process.env.OUT) await page.screenshot({path:path.join(process.env.OUT,'solved-'+width+'.png'),fullPage:true})
   const [d]=await Promise.all([page.waitForEvent('download'),page.click('#json')])
   assert.equal(d.suggestedFilename(),'challenge.json')
   assert.equal(fs.readFileSync(await d.path(),'utf8'),fs.readFileSync(path.join(root,'challenge.json'),'utf8'))
   await page.click('#again')
   assert.ok(await page.locator('#histories').isHidden())
   assert.equal(await page.evaluate(()=>document.activeElement.dataset.start),'0')
   await page.locator('details').evaluateAll(ds=>ds.forEach(d=>d.open=true))
   await fits()
   for(const dst of await page.locator('a').evaluateAll(as=>as.map(a=>a.getAttribute('href')))){
    if(dst.startsWith('#')) assert.equal(await page.locator(dst).count(),1)
    else {
     const [local,id]=dst.split('#')
     const target=path.join(folder,local)
     assert.ok(fs.existsSync(target),dst)
     if (id) assert.ok(fs.readFileSync(target,'utf8').includes('id="'+id+'"'),dst)
    }
   }
   await page.close()
  }
  assert.deepEqual(errors,[])
  console.log('PASS · 5 widths, 15 rule changes, keyboard, counterexamples, reset, JSON downloads, links, no external requests')
 }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
