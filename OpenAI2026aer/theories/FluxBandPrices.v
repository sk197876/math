(** OpenAI (2026), Lemma 6.2. The fixed and scale dependent bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxBandPrices.
Variable R : realType.

Variables (m q : nat) (low top loss C1 Cp t0 tc K L0 : R).
Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation peak := (pow (2* pi) (-(m%:R/2))).
Local Notation beta := (peak* E (-(9/2))).
Local Notation prof := ((5:R)*2^+m).
Local Notation H0 := ((2:R)*64^+m).
Local Notation h := (m%:R*40:R).
Local Notation A := (80*(h+1)).
Local Notation M L := (@aer_flux_window R L).
Local Notation u L := (2*(h+1)* M L).
Local Notation w L := (A* M L).
Local Notation e B L := (L* E (-B)).

(** Source for [aer_flux_band_prices]: blueprint pk:reverse,
    eq:pk:cube-range through eq:pk:bad-volume. Keep the
    index n for the dilation of the mass and the index j
    for the threshold of the dense cubes. *)
Record aer_flux_band_prices (n j : nat) (B L : R) : Prop := {
  aer_flux_price_size : 16 <= L <= B;
  aer_flux_price_window : 2 <= w L <= L;
  aer_flux_price_scale : 1 <= Lg L /\ 1 <= M L;
  aer_flux_price_mass : L0/beta*(w L)^+n <= L;
  aer_flux_price_cost : prof* peak*(40* M L)^+m <= L /\ prof*(L0* pow 2 (K-2)) <= L;
  aer_flux_price_peak : peak <= L /\ 1 <= L* low* peak;
  aer_flux_price_area : 2* H0 <= L /\ q%:R*2^+m <= L;
  aer_flux_price_weight : (1+q%:R* top)*(u L)^+m <= L;
  aer_flux_price_list : 6* `|C1|*2^+m* u L <= L /\ 6* `|Cp|*2^+m* u L <= L;
  aer_flux_price_level : forall a, B <= a ->
    E (-a) <= (L^+(j+j+10+4+2))^-1 /\
    [ /\ e a L <= 1, 0 <= e a L <= t0, e a L/low <= 1/4,
      loss* e a L/low*(1+q%:R) <= 1/4 & 2^+m* e a L <= tc ]
}.

(** Source for [aer_flux_band_constants]: blueprint eq:pk:cube-range
    and eq:pk:moment-dilation. One constant suffices for
    the fixed prices and the coefficients of powers of
    the enlargement. *)
Lemma aer_flux_band_constants : exists C : R,
    1 <= C /\
    [ /\ 2* H0 <= C, q%:R*2^+m <= C, peak <= C, (low* peak)^-1 <= C &
      prof*(L0* pow 2 (K-2)) <= C ] /\
    [ /\ L0/beta <= C, prof* peak <= C, 1+q%:R* top <= C,
      6* `|C1|*2^+m <= C & 6* `|Cp|*2^+m <= C ].
Proof.
pose u0 := Num.max (Num.max (2* H0) (q%:R*2^+m))
  (Num.max peak (Num.max ((low* peak)^-1) (prof*(L0* pow 2 (K-2))))).
pose v0 := Num.max (Num.max (L0/beta) (prof* peak))
  (Num.max (1+q%:R* top) (Num.max (6* `|C1|*2^+m) (6* `|Cp|*2^+m))).
pose C := Num.max 1 (Num.max u0 v0).
have le : Num.max 1 (Num.max u0 v0) <= C := lexx _.
rewrite /u0 /v0 !ge_max in le.
move: le=> /andP[one /andP[/andP[/andP[a b] /andP[c /andP[d e0]]]
  /andP[/andP[f g] /andP[h0 /andP[i j]]]]].
by exists C; split=> //; split; split.
Qed.
End FluxBandPrices.
