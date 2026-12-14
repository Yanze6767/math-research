# Rebuild the finite checks. No network access is required.
PYTHON ?= python3
CXX ?= c++
CXXFLAGS ?= -O3 -Wall -Wextra -pedantic
XELATEX ?= xelatex
NOTES := near-langford two-holes two-defects xrays skolem chord-genus balanced edges nesting insertion distance binomial forest ternary partitions quadratic double-words
# Set PDF timestamp to the revision date of this collection (2026-12-14 UTC).
SOURCE_DATE_EPOCH ?= 1797206400
.PHONY: lean lean-index check check-near-langford check-two-holes check-two-holes-fresh check-two-defects check-xrays check-skolem check-chord-genus check-balanced check-edges check-nesting check-insertion check-distance check-binomial check-forest check-ternary check-partitions check-quadratic check-double-words pdf $(addprefix pdf-,$(NOTES))

check: check-near-langford check-two-holes check-two-defects check-xrays check-skolem check-chord-genus check-balanced check-edges check-nesting check-insertion check-distance check-binomial check-forest check-ternary check-partitions check-quadratic check-double-words

build:
	mkdir -p build

LANGFORD_CERT := build/near-langford/near-langford-certificate.txt

$(LANGFORD_CERT): near-langford/export_certificate.py near-langford/construct.py LICENSES/MIT.txt $(wildcard formal/MathResearch/Langford/Cases*.lean) | build
	mkdir -p build/near-langford
	$(PYTHON) near-langford/export_certificate.py > $@.tmp
	mv $@.tmp $@

pdf-near-langford: $(LANGFORD_CERT)

.PHONY: check-near-langford-pdf
check-near-langford-pdf: $(LANGFORD_CERT)
	pdfdetach -savefile near-langford-certificate.txt -o build/near-langford/extracted.txt near-langford/proof.pdf
	cmp $(LANGFORD_CERT) build/near-langford/extracted.txt
	@echo "Near-Langford PDF certificate matches the Lean tables."

check-near-langford: $(LANGFORD_CERT) | build
	$(PYTHON) near-langford/check.py > build/near-langford.txt
	diff -u near-langford/checks.txt build/near-langford.txt
	$(PYTHON) near-langford/construct.py 4 10 17 | grep -Fx 'Word 12 6 17 15 13 8 4 6 16 11 4 14 12 8 9 7 5 13 15 17 11 5 7 9 16 14'
	$(PYTHON) near-langford/construct.py 4 10 17 --at 20 | grep -Fx '17'
	$(PYTHON) near-langford/construct.py 4 10 17 --blocks | grep -Fx 'Row 1211'
	$(PYTHON) near-langford/construct.py 3 7 13 | grep -F 'opposite parity'
	$(PYTHON) near-langford/construct.py 4 6 12 | grep -F 'exceeds'
	! $(PYTHON) near-langford/construct.py 4 3 17 > /dev/null 2>&1
	! $(PYTHON) near-langford/construct.py 4 10 17 --at 27 > /dev/null 2>&1
	@echo "Near-Langford checks passed."

build/holes-%: two-holes/%.cpp $(wildcard two-holes/*.hpp) | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

HOLES := build/holes-produce build/holes-verify build/holes-small build/holes-construct

check-two-holes: $(HOLES)
	$(PYTHON) two-holes/check.py > build/two-holes.txt
	diff -u two-holes/checks.txt build/two-holes.txt
	@echo "Two-vacancy checks passed."

check-two-holes-fresh: $(HOLES)
	$(PYTHON) two-holes/check.py --fresh > build/two-holes-fresh.txt
	diff -u two-holes/checks.txt build/two-holes-fresh.txt
	@echo "Two-vacancy search and checks passed without stored hints."

check-two-defects: | build
	$(PYTHON) two-defects/check.py > build/two-defects.txt
	diff -u two-defects/checks.txt build/two-defects.txt
	$(PYTHON) two-defects/construct.py 20 9 15 | grep -F 'Word:'
	$(PYTHON) two-defects/construct.py 6 1 2 | grep -F 'No solution'
	! $(PYTHON) two-defects/construct.py 7 7 7 > /dev/null 2>&1
	@echo "Two-defect Skolem checks passed."

check-xrays: | build
	$(PYTHON) xrays/check.py > build/xrays.txt
	diff -u xrays/checks.txt build/xrays.txt
	@echo "Permutation X-ray checks passed."

build/skolem-audit: skolem/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-skolem: build/skolem-audit
	./build/skolem-audit > build/skolem.txt
	diff -u skolem/checks.txt build/skolem.txt
	@echo "Skolem-type sequence checks passed."

build/chord-audit: chord-genus/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-chord-genus: build/chord-audit
	./build/chord-audit > build/chord-ranges.txt
	$(PYTHON) chord-genus/check.py build/chord-ranges.txt > build/chord-genus.txt
	diff -u chord-genus/checks.txt build/chord-genus.txt
	@echo "Chord genus checks passed."

build/balanced-audit: balanced/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-balanced: build/balanced-audit
	$(PYTHON) balanced/check.py > build/balanced.txt
	./build/balanced-audit >> build/balanced.txt
	diff -u balanced/checks.txt build/balanced.txt
	@echo "Balanced genus spectrum checks passed."

check-edges: | build
	$(PYTHON) edges/check.py > build/edges.txt
	diff -u edges/checks.txt build/edges.txt
	$(PYTHON) edges/analyze.py ABACBC --counts | grep -F 'Minimum property: no (2 failing edges)'
	printf '1 2 1 2\n' | $(PYTHON) edges/analyze.py --labels --summary | grep -F 'Maximum property: yes (0 failing edges)'
	$(PYTHON) edges/analyze.py ABACBC --summary --witness 1 | grep -F 'Genus 1, one boundary: 010'
	! $(PYTHON) edges/analyze.py ABAB --witness 4 > /dev/null 2>&1
	! $(PYTHON) edges/analyze.py AABC > /dev/null 2>&1
	@echo "Marked edge checks passed."

build/nesting-audit: nesting/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-nesting: build/nesting-audit
	$(PYTHON) nesting/check.py > build/nesting.txt
	./build/nesting-audit < nesting/witnesses.txt >> build/nesting.txt
	diff -u nesting/checks.txt build/nesting.txt
	@echo "Nesting-index checks passed."

build/nesting-index: insertion/main.cpp insertion/analysis.hpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

build/profile-audit: insertion/audit.cpp insertion/analysis.hpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-insertion: build/nesting-index build/profile-audit
	./build/profile-audit < nesting/witnesses.txt > build/insertion.txt
	diff -u insertion/checks.txt build/insertion.txt
	test "$$(./build/nesting-index --index AXABXB)" = "2"
	test "$$(printf '10 10 20 20\n' | ./build/nesting-index --labels --index)" = "1"
	test "$$(./build/nesting-index ABCDBEDAEC | tail -1)" = "Preserving pairs: 66 of 66"
	! ./build/nesting-index ABBAA > /dev/null 2>&1
	@echo "Index and insertion checks passed."

check-distance: | build
	$(PYTHON) distance/check.py > build/distance.txt
	diff -u distance/checks.txt build/distance.txt
	@echo "Pattern distance checks passed."

check-binomial: | build
	$(PYTHON) binomial/check.py > build/binomial.txt
	diff -u binomial/checks.txt build/binomial.txt
	@echo "Binomial checks passed."

build/%: forest/%.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -lgmpxx -lgmp -o $@

check-forest: build/verify build/product
	$(PYTHON) forest/bounds.py > build/forest.txt
	./build/verify build/counts.txt >> build/forest.txt
	./build/product < build/counts.txt >> build/forest.txt
	diff -u forest/checks.txt build/forest.txt
	@echo "Forest checks passed, including 18,000 pairs from two expansions."

build/audit: ternary/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -lgmpxx -lgmp -o $@

check-ternary: build/audit
	$(PYTHON) ternary/check.py build/witnesses.txt > build/ternary.txt
	./build/audit ternary/patterns.txt build/witnesses.txt >> build/ternary.txt
	diff -u ternary/checks.txt build/ternary.txt
	@echo "Ternary checks passed with independent word enumeration."

build/partition-audit: partitions/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -lgmpxx -lgmp -o $@

check-partitions: build/partition-audit
	$(PYTHON) partitions/check.py build/partition-counts.txt > build/partitions.txt
	./build/partition-audit < build/partition-counts.txt >> build/partitions.txt
	diff -u partitions/checks.txt build/partitions.txt
	@echo "Double partition checks passed."

build/quadratic-audit: quadratic/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-quadratic: build/quadratic-audit
	$(PYTHON) quadratic/check.py build/quadratic-examples.txt > build/quadratic.txt
	diff -u quadratic/examples.txt build/quadratic-examples.txt
	./build/quadratic-audit < build/quadratic-examples.txt >> build/quadratic.txt
	diff -u quadratic/checks.txt build/quadratic.txt
	@echo "Quadratic checks passed."

build/word-audit: double-words/audit.cpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $< $(LDFLAGS) -o $@

check-double-words: build/word-audit
	$(PYTHON) double-words/check.py build/words.txt > build/double-words.txt
	./build/word-audit < build/words.txt >> build/double-words.txt
	diff -u double-words/checks.txt build/double-words.txt
	@echo "Double occurrence word checks passed."

pdf: $(addprefix pdf-,$(NOTES))

$(addprefix pdf-,$(NOTES)): pdf-%: | build
	@mkdir -p build/$*
	@set -e; for pass in 1 2; do \
	  SOURCE_DATE_EPOCH=$(SOURCE_DATE_EPOCH) FORCE_SOURCE_DATE=1 \
	    $(XELATEX) -no-shell-escape -halt-on-error -interaction=nonstopmode \
	      -output-directory=build/$* $*/proof.tex > build/$*/compile.txt || \
	      { tail -n 40 build/$*/compile.txt; exit 1; }; \
	done
	@cp build/$*/proof.pdf $*/proof.pdf

lean:
	cd formal && lake build

lean-index: lean | build
	cd formal && lake env lean RunIndex.lean > ../build/lean-index.txt
	printf '1\n2\n4\n9\n17\n17\n' | diff -u - build/lean-index.txt
	cat build/lean-index.txt
