(** OpenAI (2026), Lemma 6.2. Separate the two estimates on the flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxYoung.
Variable R : realType.

(** Source for [aer_flux_young]: blueprint eq:pk:flux-lower
    and eq:pk:bad-flux. Retain the parameter in the quadratic
    inequality until the two regions have been distinguished. *)
Lemma aer_flux_young (A F C b : R) :
    0 <= A -> 0 <= C -> F^+2 <= A* C -> 0 < b ->
    F <= (4* b)^-1* A+b* C.
Proof.
move=> an cn sq bp.
have big := aer_flux_quadratic (2* b) cn an (ltac:(by rewrite mulrC) : F^+2 <= C* A).
have pos := mulr_gt0 (ltr0n R 4) bp.
rewrite -(ler_pM2l pos) mulrDr mulrA mulfV ?gt_eqF // mul1r.
by rewrite expr2 in big; nra.
Qed.

(** Source for [aer_flux_two_regions]: blueprint eq:pk:bad-flux.
    On the excluded cubes B controls the squared multiplier.
    Off these cubes D controls the energy. *)
Lemma aer_flux_two_regions (A F C B D a b : R) :
    0 < a -> 0 < b ->
    0 <= A -> 0 <= C -> F^+2 <= A* C ->
    0 <= B -> 0 <= D -> (A <= B \/ C <= D) ->
    F <= (4* b)^-1* A+(4* a)^-1* C+a* B+b* D.
Proof.
move=> ap bp an cn sq bn dn side.
have pn := ltW ap; have qn := ltW bp.
have un : 0 <= (4* b)^-1* A by rewrite mulr_ge0 // invr_ge0 mulr_ge0 ?ler0n.
have vn : 0 <= (4* a)^-1* C by rewrite mulr_ge0 // invr_ge0 mulr_ge0 ?ler0n.
case: side=> le.
- have est := aer_flux_young cn an (ltac:(by rewrite mulrC) : F^+2 <= C* A) ap.
  by have := ler_wpM2l pn le; have := mulr_ge0 qn dn; lra.
have est := aer_flux_young an cn sq bp.
by have := ler_wpM2l qn le; have := mulr_ge0 pn bn; lra.
Qed.
End FluxYoung.
