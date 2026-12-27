PYTHON ?= python
export SOURCE_DATE_EPOCH ?= 1798372800
export FORCE_SOURCE_DATE = 1
export TZ = UTC
LATEX = latexmk -pdf -pdflatex='pdflatex -no-shell-escape %O %S' -halt-on-error -interaction=nonstopmode

.PHONY: help integrity verify formal paper
help:
	@echo 'make integrity    Check the distributed file hashes'
	@echo 'make verify       Check hashes and run the Python suite'
	@echo 'make formal       Run the Lean audit after fetching its dependencies'
	@echo 'make paper        Rebuild both PDFs under build/'

integrity:
	$(PYTHON) verify.py --integrity-only

verify:
	$(PYTHON) verify.py --jobs 3

formal:
	cd lean && lake build

paper:
	mkdir -p build
	cd paper && $(LATEX) -outdir=../build records.tex
	cd paper && $(LATEX) -outdir=../build project.tex
	cp build/records.pdf build/Shared-Records-Preprint.pdf
	cp build/project.pdf build/Shared-Records.pdf
