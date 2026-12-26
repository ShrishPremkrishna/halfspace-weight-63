export SOURCE_DATE_EPOCH = 1798243200
export FORCE_SOURCE_DATE = 1

.PHONY: pdf check
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build global.tex
	cp build/global.pdf paper/global.pdf

check:
	python3 -B check.py
	python3 -B global_630_check.py
	python3 -B test_certificate.py
