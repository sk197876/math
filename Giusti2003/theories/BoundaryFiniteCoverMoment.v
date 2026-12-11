(** Giusti (2003), Theorems 10.2 and 10.3, pp. 351–353.
    Sum the nonnegative local quadratic estimates on a finite cover
    to control the moment on the whole domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureRestriction FiniteBorelProductRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralComparison MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  EllipticFiniteTestIntegrals RestrictedTotalLone TotalScalarCutoff PartialFunctionBasic
  PartialExtendedOrderLoci RadialHolderExtensionPolar ExtendedRealOrderTopology.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFiniteCoverMoment.
Variables (R : realType) (X : choiceType) (J : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set X.
Local Notation nu := (measure_restrict mu U).
Local Notation hn := (measure_restrict_is_measure hm U).
Variable P : J -> set X.
Hypotheses (hP : forall j, P j `<=` U) (hPM : forall j, measure_measurable mu (P j))
  (hCover : U `<=` \bigcup_j P j).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).

Theorem giusti_10_3_finite_cover_moment (f : X -> R) (a : J -> R) :
  (forall x, 0 <= f x) -> is_measure_measurable_function nu (real_total_integrand f) ->
  (forall j, I (measure_restrict mu (P j)) f (a j)) ->
  exists b, I nu f b /\ 0 <= b <= \sum_j a j.
Proof.
move=> hF hMeas hA.
pose c j := total_scalar_cutoff (P j) f.
have hLocal j : I nu (c j) (a j).
  apply: (@restricted_real_integral_cutoff_iff R X nu hn (P j) f (a j)%:E
    (@measure_restrict_measurable R X mu U (P j) (hPM j))).1.
  by rewrite (@measure_restrict_nested_subset R X mu U (P j) (@hP j)); exact: hA j.
have hMajor := @elliptic_finite_test_integrals_sum R X nu hn J c a hLocal.
have hDom : measure_almost_everywhere nu
    (partial_extended_le_locus (real_total_integrand f) (real_total_integrand (fun x => \sum_j c j x))).
  apply: (@measure_almost_everywhere_mono R X nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R X mu hm U))=> x hx.
  exists (f x)%:E, (\sum_j c j x)%:E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin.
  have [j _ hj] := @hCover x hx.
  rewrite (bigD1 j) //= /c total_scalar_cutoff_on // lerDl.
  apply: sumr_ge0=> i _.
  case: (pselect (P i x))=> hi; [by rewrite total_scalar_cutoff_on | by rewrite total_scalar_cutoff_off].
have [b [d [hb [hd hbD]]]] := @measurable_integral_comparison R X nu hn _ _ hMeas hMajor.1 hDom
  (or_introl (ex_intro _ _ (conj hMajor (ltry _)))).
rewrite (measure_integral_unique hd hMajor) in hbD.
have hb0 := @total_integral_nonnegative R X nu f b hn hF hb.
have hFinite : b \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hbD (ltry _).
exists (fine b); rewrite fineK //.
split; first exact: hb.
apply/andP; split; [by rewrite -lee_fin fineK | by rewrite -lee_fin fineK].
Qed.
End BoundaryFiniteCoverMoment.
