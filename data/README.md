# Origin and transformation

Open Power System Data. 2020. Data Package Household Data. Version 2020-04-15. [Source package and primary providers](https://data.open-power-system-data.org/household_data/2020-04-15/). Primary data from various sources, for a complete list see URL. The two series used here come from CoSSMic. [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Higgs AI transformed these data for this experiment. The providers have not endorsed this work.

[Original quarter-hour CSV](https://data.open-power-system-data.org/household_data/2020-04-15/household_data_15min_singleindex.csv) · SHA-256 `eca7dee5ac6e53373cd0209bc05ba3383cd860bfa5d5e995f74fa78db8857c58`

[prepare.py](prepare.py) validates that file, converts kWh counters to integer Wh and takes adjacent differences. It labels intervals by the later endpoint in UTC. A site-month is eligible only if all three counters are present at both ends of every interval. Four partial site-months were omitted. No new values were imputed. [coverage.json](coverage.json) records exclusions, flags and counts.

[months.txt](months.txt) alternates a site-month key and row count with that many rows of four integers. They denote grid import, two photovoltaic differences and a flag for a relevant upstream interpolation at either endpoint. Only grid import enters the peak study. The warehouse (industrial1) has 22 complete months and the research site (industrial3) has 15. Among 108,192 intervals, 5,074 carry the flag. The replay uses integer thousandths of Wh, four readings per rolling hour and no cross-month windows.

To reproduce the files, run the following in a new directory using the exact original CSV. The script writes two files in the current directory. Python 3.11 or newer is recommended.

```sh
python3 -IBS /path/to/repo/data/prepare.py /path/to/household_data_15min_singleindex.csv
cmp months.txt /path/to/repo/data/months.txt
cmp coverage.json /path/to/repo/data/coverage.json
```

The offline verification uses the packaged derivative. It requires no downloads. [Experiment details](../docs/evidence.md)
