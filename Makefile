PROJECTS := Federer1969 Allard1972 DPDRG2018 DPGPR2026 GT2001 Giusti2003 Hajlasz2000 Giaquinta1998 Kolasinski2026hsys \
  LovaszPlummer1986 Menne2009 Menne2010 Zygmund1959 ONeil1963 Simon1983 Simon1997 Menne2012 Menne2013 \
  Allard1976 Carmo1992 Federer1959 Grafakos2014 Isakov1987 Kolasinski2017 KolasinskiMenne2017 Santilli2019d \
  Whitney1934 Kolasinski2026hor CalderonZygmund1952 HytonenKairema2012 OpenAI2026aer

.DEFAULT_GOAL := all
.PHONY: all $(PROJECTS)
all: Kolasinski2026hsys OpenAI2026aer

Allard1972 GT2001: Federer1969
DPDRG2018: Allard1972
DPGPR2026: DPDRG2018
Giusti2003: GT2001
Hajlasz2000 Giaquinta1998: Giusti2003
Kolasinski2026hsys: DPGPR2026 Hajlasz2000 Giaquinta1998

Carmo1992 Federer1959 Grafakos2014 HytonenKairema2012 Isakov1987 Simon1997 Whitney1934: Federer1969
Allard1976 Kolasinski2017 Menne2009 Simon1983: Allard1972
Zygmund1959: GT2001
ONeil1963: Zygmund1959
Menne2010: Menne2009 LovaszPlummer1986
KolasinskiMenne2017: Menne2010
Menne2012: Menne2010 ONeil1963 Giusti2003 Simon1983
Menne2013: Giusti2003 Simon1997
Santilli2019d: Isakov1987 Allard1972
CalderonZygmund1952: Giusti2003
Kolasinski2026hor: Allard1976 Grafakos2014 Menne2012 Menne2013 Carmo1992 Federer1959 KolasinskiMenne2017 \
  Kolasinski2017 Santilli2019d Whitney1934
OpenAI2026aer: Kolasinski2026hor CalderonZygmund1952 HytonenKairema2012

$(PROJECTS):
	$(MAKE) -C $@ all
