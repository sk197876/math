(** Gilbarg and Trudinger (2001), §7.1 and Lemma 7.2, pp. 146–149.
    Density of compact continuous fields in the finite-exponent
    Lebesgue space, used in the approximation argument for (7.15). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric PartialFunctionBasic
  MeasureUP RadonMeasureUP MeasureLpTotalFiniteApproximation MeasureLpDistanceLaws
  MeasureLpMembershipUP ExtendedRealOrderLimit
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP CompactSupportFunctionUP.
From GT2001 Require Import MollificationSimpleApproximation SobolevLpComplete.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContinuousDensity.
Variables (R : realType) (X : topologicalType).
Variable mu : set X -> \bar R.
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu).
Variable p : R.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation G := (@total_scalar_function R X).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).

Theorem gt_7_2_compact_continuous_dense (f : X -> R) e :
  1 <= p -> 0 < e -> L f ->
  exists v : X -> R, compactly_supported_continuous_functions v /\ L v /\
    N (fun x => v x-f x) < e.
Proof.
move=> hp he hf.
have hF := (@total_scalar_lp_finite_equivalence R X mu hm p f).1 hf.
have [g [hG [hFin hLim]]] := @measure_lp_total_finite_image_approximation R X R^o
  NS GS mu hm p f hF.
have he2 : 0 < e/2 by rewrite divr_gt0 ?ltr0n.
have heE : (0 < (e/2)%:E)%E by rewrite lte_fin.
have [j hj] := hLim.2 (e/2)%:E heE.
have hg : L (g j) := (@total_scalar_lp_finite_equivalence R X mu hm p _).2 (hG j).
have hNear := hj j (leqnn j).
rewrite (@measure_lp_distance_symmetric R X R^o NS GS mu hm p _ _
    hp hF.2.1 (hG j).2.1)
  (@gt_scalar_lp_total_distance R X mu hm p hp (g j) f hg hf) lte_fin in hNear.
have [v [hv [hDiff hNearV]]] := @gt_7_2_finite_image_compact_continuous_approximation
  R X mu hm hr p (g j) (e/2) hp he2 hg (hFin j).
have eV : v = (fun x => (v x-g j x)+g j x) by apply: funext=> x; rewrite subrK.
have hV : L v by rewrite eV; exact: (@total_scalar_lp_add R X mu hm p%:E _ _ hDiff hg).
exists v; split=> //; split=> //.
have hSplit : (fun x => v x-f x) = (fun x => (v x-g j x)+(g j x-f x)).
  by apply: funext=> x; rewrite addrA subrK.
rewrite hSplit.
have hTriangle := @function_seminorm_triangle _ _ _ _
  (finite_total_scalar_lp_norm_laws hm p%:E) _ _ hDiff
  (@total_scalar_lp_subtract R X mu hm p%:E _ _ hg hf).
apply: le_lt_trans hTriangle _.
by rewrite (splitr e); exact: ltrD hNearV hNear.
Qed.
End ContinuousDensity.
