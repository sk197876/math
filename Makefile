PROJECTS := Federer1969 Allard1972 DPDRG2018 DPGPR2026 GT2001 Giusti2003 Hajlasz2000 Giaquinta1998 Kolasinski2026hsys

.DEFAULT_GOAL := all
.PHONY: all $(PROJECTS)
all: Kolasinski2026hsys

Allard1972 GT2001: Federer1969
DPDRG2018: Allard1972
DPGPR2026: DPDRG2018
Giusti2003: GT2001
Hajlasz2000 Giaquinta1998: Giusti2003
Kolasinski2026hsys: DPGPR2026 Hajlasz2000 Giaquinta1998

$(PROJECTS):
	$(MAKE) -C $@ all
