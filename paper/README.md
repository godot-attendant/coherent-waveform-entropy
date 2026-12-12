# Building the preprint

[Compiled PDF](main.pdf) · [Main TeX file](main.tex) · [Proof map](../docs/proof-map.md) · [Numerical data](../numeric/CERTIFICATE.md)

The vector figures are included. From the repository root, use Tectonic with access to its TeX bundle. The build tested for v1.0.0 used Tectonic `0.17.0+20260731` and the following commands in a POSIX shell.

~~~sh
cd paper
SOURCE_DATE_EPOCH=1797091800 tectonic --keep-logs main.tex
~~~

In PowerShell, use

~~~powershell
Set-Location -LiteralPath paper
$env:SOURCE_DATE_EPOCH = '1797091800'
tectonic --keep-logs main.tex
~~~

The output has 16 A4 pages. In the log, check for missing glyphs, unresolved references and overfull boxes. The first run may download fonts and packages. TeX bundle and backend differences can affect binary metadata. The source links in the paper point to `v1.0.0`.

## Redraw the figures

Run these commands from the repository root **before** setting the TeX epoch in the shell. They overwrite the two figure PDFs and the repository's SVG plot.

~~~sh
python -m pip install -r paper/requirements.txt
python scripts/figures.py
~~~

The [script](../scripts/figures.py) uses its own default epoch of `1797033600` for the plot files. Figure 1 integrates differences between the 16 four-letter paths and groups the resulting entries by the number of up steps. Figure 2 uses the [stored block table](../numeric/intervals.json). The width in its right panel is computed by rational subtraction before conversion to plotting coordinates.
