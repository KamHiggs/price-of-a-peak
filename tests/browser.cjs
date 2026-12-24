// Optional offline rendering check using an existing Chrome and playwright-core.
const { chromium } = require(process.env.PLAYWRIGHT || 'playwright-core')
const assert = require('node:assert/strict'), path = require('node:path'), url = require('node:url')
const stats = require('../results/summary.json')
const cases = require('../results/constructions.json')
const file = url.pathToFileURL(path.resolve(__dirname, '../lab.html')).href
;(async () => {
 const browser = await chromium.launch({executablePath:process.env.CHROME || '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', headless:true,
   args:['--disable-background-networking','--disable-sync']})
 try {
  const page=await browser.newPage({offline:true}), errors=[]
  page.on('pageerror',e=>errors.push(String(e)))
  page.on('request',r=>{if (r.url() !== file) errors.push(r.url())})
  page.setDefaultTimeout(3000)
  await page.goto(file)
  for(const width of [320,390,768,1230]){
   await page.setViewportSize({width,height:900})
   assert.equal(await page.locator('.unknown').count(),2)
   for(const mode of ['fine','whole']){
    await page.selectOption('#precision',mode)
    for(const n of [2,4,12,200,100]){
     await page.locator('#n').fill(String(n))
     assert.equal(await page.locator('#laterCount').textContent(),String(mode==='whole'?n/2+1:n))
     assert.equal(await page.locator('#batchCount').textContent(),String(n))
     assert.equal(await page.evaluate(()=>document.body.scrollWidth<=innerWidth),true)
    }
   }
   await page.click('#reveal')
   assert.deepEqual(await page.locator('#traces .pair b').allTextContents(),['Peak 8 · first hour','Peak 10 · last hour'])
   assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true)
   if(process.env.OUT) await page.screenshot({path:path.join(process.env.OUT,'lab-'+width+'.png'),fullPage:true})
   await page.click('#reveal')
   for(let a=0;a<5;a++){
    await page.locator('#cut').fill(String(a))
    assert.equal(await page.locator('#verdict').textContent(),a<2?'Request one report · the first hour':'Answer offline · 10 in the last hour')
    assert.equal(await page.evaluate(()=>document.body.scrollWidth<=innerWidth),true)
   }
   await page.locator('#cut').fill('1')
   for(const key of ['initial','targeted']){
    await page.selectOption('#family',key)
    for(const [b,v] of Object.entries(stats[key].by_capacity)){
     await page.selectOption('#cap',b)
     const metrics=await page.locator('[data-k]').evaluateAll(els=>els.map(el=>[el.dataset.k,Number(el.textContent.replaceAll(',',''))]))
     assert.equal(metrics.length,4)
     for(const [k,n] of metrics) assert.equal(n,v[k].calls)
     assert.equal(await page.evaluate(()=>document.body.scrollWidth<=innerWidth),true)
    }
   }
   await page.selectOption('#family','initial')
   await page.selectOption('#cap','4')
  }
  for(const r of cases){
   await page.locator('#size').fill(String(r.capacity))
   assert.deepEqual((await page.locator('#greedy,#cycle').allTextContents()).map(Number),[r.first,r.cyclic])
  }
  assert.deepEqual(errors,[])
  const svg=await browser.newPage({offline:true,viewport:{width:1100,height:478}})
  for(const name of ['grid','peak']){
   await svg.goto(url.pathToFileURL(path.resolve(__dirname,'../assets',name+'.svg')).href)
   assert.equal(await svg.locator('parsererror').count(),0)
   if(process.env.OUT) await svg.screenshot({path:path.join(process.env.OUT,name+'.png')})
  }
  console.log('PASS · 4 widths, 40 grid settings, 20 offline decisions, 40 replay settings, 31 stress cases, no external page requests')
 } finally { await browser.close() }
})().catch(e=>{console.error(e);process.exitCode=1})
