(** OpenAI (2026), Lemma 8.1. The scales for the local estimates of density and signed excess. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness MeasureSubsetIntegral.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import MassExcess MassLinear RadialKernel RadialWeights
  InwardCollarDepth InwardMesh InwardScales.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSmallness.
Variables (R : realType) (m q : nat).
Local Notation pow := (@real_power R).
Local Notation h := (@aer_inward_sigma R).
Local Notation sig d := (pow d (1/4)).
Local Notation err d := (pow d (3/2)).
Variables (L X : R).
Local Notation l r d := (aer_inward_mesh r (h d) L).


(** Source for [aer_inward_charge_size]: blueprint eq:in:localdensity.
    Here X bounds the sum of the two charges in units of the
    squared ratio of the physical height to the mesh. *)
Definition aer_inward_charge_size (d : R) := X*(4*L)^+2*err d.

Local Notation e := aer_inward_charge_size.

(** Source for [aer_inward_power_budget]: blueprint eq:in:localscalar.
    Choose a small height once for each of the fixed
    inequalities imposed on the covering balls. *)
Lemma aer_inward_power_budget (C D : R) :
  0 < D -> exists a, 0 < a /\ forall d,
    0 < d <= a -> d <= 1 -> C*err d < D.
Proof.
move=> dp.
have pos : 0 < 1+ `|C| by have := normr_ge0 C; lra.
exists (D/(1+ `|C|)); split; first exact (divr_gt0 dp pos).
move=> d /andP[d0 small] d1.
have low := real_power_exponent_order_below_one (ltW d0) d1 ltr01
  (ltac:(by lra) : (1:R) <= 3/2).
rewrite (real_power_one_exponent (ltW d0)) in low.
have ep := real_power_nonnegative d (3/2).
apply: (le_lt_trans (ler_wpM2r ep (ler_norm C))).
apply: (le_lt_trans (ler_wpM2l (normr_ge0 C) low)).
by rewrite ler_pdivlMr // mulrDr mulr1 [d* `|C|]mulrC in small; lra.
Qed.

(** Source for [aer_inward_count_threshold]: blueprint eq:in:localscalar.
    Use separate tolerances for the count theorem, the exceptional
    volume and the fixed comparison test. *)
Theorem aer_inward_count_threshold (A H T F t0 volume : R) :
  0 <= X -> 0 < t0 -> 0 < volume ->
  exists a, 0 < a /\ forall d, 0 < d <= a -> d <= 1 ->
    [ /\ 0 <= e d <= t0,
      2*(5^+m*(A*(2*(H*e d)))) < volume &
      F*T*8^+m*e d*(1+q%:R) <= 1/4 ].
Proof.
move=> xn tp vp.
pose U := X*(4*L)^+2.
have [a [ap size]] := aer_inward_power_budget U tp.
have [b [bp overlap]] := aer_inward_power_budget (2*(5^+m*(A*(2*(H*U))))) vp.
have [c [cp test]] := aer_inward_power_budget (F*T*8^+m*U*(1+q%:R))
  (ltac:(by lra) : (0:R) < 1/4).
exists (Num.min a (Num.min b c)); split; first by rewrite !lt_min ap bp cp.
move=> d /andP[dp small] d1.
rewrite !le_min in small; move/andP: small=> [da /andP[db dc]].
split.
- apply/andP; split.
  + exact (mulr_ge0 (mulr_ge0 xn (sqr_ge0 _)) (real_power_nonnegative _ _)).
  exact (ltW (size _ (andb_true_intro (conj dp da)) d1)).
- have eqn : 2*(5^+m*(A*(2*(H*e d)))) = 2*(5^+m*(A*(2*(H*U))))*err d.
    by rewrite /aer_inward_charge_size /U; ring.
  rewrite eqn; exact (overlap _ (andb_true_intro (conj dp db)) d1).
have eqn : F*T*8^+m*e d*(1+q%:R) = F*T*8^+m*U*(1+q%:R)*err d.
  by rewrite /aer_inward_charge_size /U; ring.
rewrite eqn; exact (ltW (test _ (andb_true_intro (conj dp dc)) d1)).
Qed.

Hypothesis large : 1 <= L.

(** Source for [aer_inward_mesh_ratio]: blueprint eq:in:localdensity.
    The fixed enlargement is chosen before the mesh.
    Its square enters the density estimate. *)
Lemma aer_inward_mesh_ratio r d :
  0 < r -> 0 < d ->
  0 < l r d /\ (d*r/l r d)^+2 = (4*L)^+2*err d.
Proof.
move=> rp dp.
have fp := mulr_gt0 (ltr0n R 4) (lt_le_trans ltr01 large).
have den := exprn_gt0 2 (real_power_strictly_positive (1/8) dp).
have lp : 0 < l r d := divr_gt0 (mulr_gt0 den rp) fp.
split=> //.
have same : d*r/l r d = (4*L)*(d/h d^+2).
  apply: (mulIf (lt0r_neq0 lp)).
  have eqn : 4*L*(d/h d^+2)* l r d = d/h d^+2*(l r d*(4*L)) by ring.
  rewrite (divfK (lt0r_neq0 lp)) eqn /aer_inward_mesh (divfK (lt0r_neq0 fp)).
  by rewrite mulrA (divfK (lt0r_neq0 den)).
by rewrite same exprMn (aer_inward_height_ratio dp).
Qed.

(** Source for [aer_inward_physical_scales]: blueprint eq:in:bulksigned.
    The bound on height by the mesh is used for the ambient
    mass comparison. The bound by the quarter power is used
    in the fresh application of Theorem 3.1. *)
Theorem aer_inward_physical_scales :
  exists a, 0 < a /\ forall d r B,
    0 < d <= a -> d <= 1 -> 0 < r <= 1 -> 2 <= B ->
    [ /\ 0 < h d, 8*h d <= 1, d*r <= l r d &
      l r d+d*r <= B*sig d ].
Proof.
have [a [ap upper]] := aer_inward_power_budget ((4*L)^+2) ltr01.
have [b [bp small]] := @aer_inward_scales R.
exists (Num.min a b); split; first by rewrite lt_min ap bp.
move=> d r B /andP[dp low] d1 /andP[rp r1] big.
rewrite le_min in low; move/andP: low=> [da db].
have [hp tiny high] := small _ _ (andb_true_intro (conj dp db)) d1 r1.
have [lp same] := aer_inward_mesh_ratio rp dp.
have size := upper _ (andb_true_intro (conj dp da)) d1.
rewrite -same expr2 in size.
split=> //.
- have le : d*r/l r d <= 1 by nra.
  by rewrite ler_pdivrMr // mul1r in le.
have [_ _ _ le] := @aer_inward_mesh_size R r (h d) L rp hp tiny large.
have last0 := ler_piMr (sqr_ge0 (h d)) r1.
have step := ler_wpM2r (sqr_ge0 (h d)) big.
by rewrite -(aer_inward_sigma_square dp); lra.
Qed.
End InwardSmallness.
