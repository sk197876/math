(** OpenAI (2026), Lemma 6.2. Pointwise bounds on the cube and its complement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision.
From OpenAI2026aer Require Import IntegralCauchy FluxTruncation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxCap.
Variable R : realType.

Local Notation pow := (@real_power R).

(** Source for [aer_flux_high_point]: blueprint eq:pk:bad-flux.
    On an excluded cube, q bounds the kernel and P bounds
    the kernel times the p-th power of the multiplier.
    Both functions may be chosen before the integration. *)
Lemma aer_flux_high_point (p h G V q P : R) :
    2 < p -> 0 < h -> 0 <= G -> 0 <= V -> G <= q ->
    G* pow V p <= P ->
    G* V^+2 <= h^+2* q+(pow h (p-2))^-1* P.
Proof.
move=> p2 hp gn vn gq pv.
have pre := ler_wpM2l gn (aer_flux_truncation p2 hp vn).
have bn : 0 <= (pow h (p-2))^-1 by rewrite invr_ge0; exact: real_power_nonnegative.
rewrite mulrDr [G* h^+2]mulrC [G*((pow h (p-2))^-1*_)]mulrCA in pre.
exact (le_trans pre (lerD (ler_wpM2l (sqr_ge0 h) gq) (ler_wpM2l bn pv))).
Qed.

(** Source for [aer_flux_cap]: blueprint eq:pk:bad-flux
    and eq:pk:reverse-fraction. T measures the tail of the tilt
    and W the tilt on the part left over inside the cube. *)
Lemma aer_flux_cap (p h b G V q P T W A F C : R) :
    2 < p -> 0 < h -> 0 <= b ->
    0 <= A -> 0 <= C -> F^+2 <= A* C -> 0 <= q -> 0 <= P ->
    0 <= T -> 0 <= W ->
    ([ /\ 0 <= G, 0 <= V, G <= q, G* pow V p <= P & A <= G* V^+2 ]
      \/ C <= T \/ C <= b* W) ->
    [ /\ 0 <= A, 0 <= C, F^+2 <= A* C,
      0 <= h^+2* q+(pow h (p-2))^-1* P &
      0 <= T+b* W /\ (A <= h^+2* q+(pow h (p-2))^-1* P \/ C <= T+b* W) ].
Proof.
move=> p2 hp bn an cn sq qn pn tn wn region.
have sn := mulr_ge0 bn wn.
have un : 0 <= (pow h (p-2))^-1 by rewrite invr_ge0; exact: real_power_nonnegative.
split=> //; first exact (addr_ge0 (mulr_ge0 (sqr_ge0 h) qn) (mulr_ge0 un pn)).
split; first exact (addr_ge0 tn sn).
case: region=> [[gn vn qg pv small]|[le|le]].
- left; exact (le_trans small (aer_flux_high_point p2 hp gn vn qg pv)).
- right; exact (ler_wpDr sn le).
right; exact (ler_wpDl tn le).
Qed.
End FluxCap.
