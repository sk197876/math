(** Gilbarg and Trudinger (2001), Theorem 7.4 and §7.5,
    pp. 150 and 153–154. On a domain of finite measure, convergence
    in the Sobolev component norms passes the weak derivative
    identities to the limits. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealNormUP NormMetric HilbertFormCompactness RealMetricBackground NormDifferentialUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext SymmetricMultiIndices
  MeasureUP MeasureRestriction FiniteBorelProductRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableZeroExtension SummableRealFunctionUP
  RestrictedIntegralIdentity RealSubsetIntegralGraph TotalScalarCutoff
  MeasurableGraphEquivalence ExtendedRealOrderTopology PartialFunctionUP PartialZeroExtension
  TopologicalBorel TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpLattice
  RealErrorOrderLimit RealScalarOrderLimits VectorDaniellPairingMeasurability
  ExtendedRealOrderLimit ExtendedPositivePower RealPower ConjugateExponents.
From GT2001 Require Import WeakDerivative SobolevLonePassage SobolevLocalIntegrability SobolevSpaces.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLpWeakClosure.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT = mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J := (@real_total_integrand R T).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation err f u j := (fun x : X => f j x-u x).

Theorem gt_7_4_finite_lp_local_lone_limit (f : nat -> X -> R) (u : X -> R) :
  (forall j, L (err f u j)) -> Lim (fun j => N (err f u j)) ->
  @locally_lone_converges R n U f u.
Proof.
move=> hErr hLim K hK hKU.
have hKM : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
have hKMU := @measure_restrict_measurable R T Leb U K hKM.
have hErrI j := @gt_7_5_finite_mass_lone_bound R T mu hm p hp mass
  (err f u j) hMass0 hMass (hErr j).
have [a ha] := choice hErrI.
pose cut := @total_scalar_cutoff R T K.
have hCut f0 d :
  is_measure_subset_integral mu K (J f0) d%:E <->
  is_measure_integral mu (J (cut f0)) d%:E.
  exact: (@real_subset_integral_total R T mu K f0 (cut f0) d%:E
    (@total_scalar_cutoff_on R T K f0) (@total_scalar_cutoff_off R T K f0)).
have hLocal j : exists b : R, is_measure_subset_integral Leb (K : set T)
    (J (fun x => `|f j x-u x|)) b%:E /\ `|b| <= a j.
  pose g := fun x : T => `|f j x-u x|.
  have hAm := (ha j).1.
  have hZ := @measurable_zero_extension R T (extended_real_line R) mu hm 0%E K (J g) hKMU hAm.1.
  have hCM : is_measure_measurable_function mu (J (cut g)).
    apply: (measurable_function_graph_equivalent _ hZ)=> x z.
    rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
    case: (pselect (K x))=> hx.
    - rewrite /cut total_scalar_cutoff_on //.
      by split=> [ [[_ h]|[]] // | h]; left.
    rewrite /cut total_scalar_cutoff_off //.
    split.
    - move=> [[hn _]|[_ he]]; first exact: False_rect _ (hx hn).
      exact: esym he.
    move=> he; right; split=> //; exact: esym he.
  have hDom x : `|cut g x| <= g x.
    case: (pselect (K x))=> hx.
    - by rewrite /cut total_scalar_cutoff_on // /g normr_id.
    by rewrite /cut total_scalar_cutoff_off // normr0 /g normr_ge0.
  have [b [hb hB]] := @real_total_dominated_integral R T mu hm _ _ _ hCM hAm hDom.
  have hKB := (hCut _ _).2 hb.
  have hRes := (@restricted_integral_zero_extension_iff R T mu hm K (J g) b%:E hKMU).2 hKB.
  rewrite (@measure_restrict_nested_subset R T Leb U K hKU) in hRes.
  have hL := (@restricted_integral_zero_extension_iff R T Leb hLeb K (J g) b%:E hKM).1 hRes.
  by exists b.
have [b hb] := choice hLocal.
exists b; split; first by move=> j; exact: (hb j).1.
pose C := real_power mass (finite_conjugate_exponent p)^-1.
have hE := @real_scalar_order_limit R (fun j => N (err f u j)) 0 C hLim.
rewrite mulr0 in hE.
apply: (@real_integral_error_comparison_limit R b (fun j => C*N (err f u j)) 0 _ hE).
move=> j; rewrite subr0.
exact: le_trans (hb j).2 (le_trans (ler_norm _) (ha j).2).
Qed.

Variable hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Family k q u D := (@is_sobolev_derivative_family R n U hU k q u D).
Local Notation Data := (@sobolev_derivatives R n).

Theorem gt_7_5_sobolev_family_component_limit k
    (f : nat -> X -> R) (D : nat -> Data k) (u : X -> R) (E : Data k) :
  (forall j, Family k p (f j) (D j)) ->
  L u -> Lim (fun j => N (err f u j)) ->
  (forall (i : 'I_k.+1) (a : symmetric_indices n i),
    L (E i a) /\ Lim (fun j => N (err (fun l => D l i a) (E i a) j))) ->
  Family k p u E.
Proof.
move=> hF hu hUL hD; split=> // i a.
have [hv hVL] := hD i a.
split=> //.
have hLoc (w : X -> R) := @gt_7_22_lp_locally_integrable R n U p mass w hp hMass0 hMass.
apply: (@gt_7_4_weak_derivative_of_local_lone_limit R n U hU i a u (E i a)
  f (fun j => D j i a) (hLoc _ hu) (hLoc _ hv)).
- apply: gt_7_4_finite_lp_local_lone_limit hUL.
  move=> j; exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ (hF j).1 hu).
- apply: gt_7_4_finite_lp_local_lone_limit hVL.
  move=> j; exact: (@total_scalar_lp_subtract R T mu hm p%:E _ _ ((hF j).2 i a).2 hv).
move=> j; exact: ((hF j).2 i a).1.
Qed.
End SobolevLpWeakClosure.
