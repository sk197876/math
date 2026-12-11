(** Giusti (2003), Theorem 2.10, p. 54.
    The printed averages are actual integral values divided by cell mass.
    Positivity and the parent volume formula bound each child average. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialFunctionUP
  PartialZeroExtension RealSubsetIntegralGraph SummableSubsetRestriction
  SummableRealFunctionUP LatticeL1ApproximationLaws
  EuclideanLebesgueHaar EuclideanLebesgueDimensions EuclideanInnerProduct InnerMetric GrassmannAbbreviations
  ExtendedRealOrderTopology.
From Giusti2003 Require Import CalderonZygmundCubes CalderonZygmundCubeVolume.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Integrals.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable g : X -> R.
Hypotheses (hG : is_measure_summable mu (real_total_integrand g))
  (hg : forall x, 0 <= g x).

Definition giusti_calderon_zygmund_cutoff (A : set X) (x : X) :=
  if pselect (A x) then g x else 0.

Definition giusti_calderon_zygmund_integral (A : set X) :=
  fine (measure_lower_integral mu (real_total_integrand (giusti_calderon_zygmund_cutoff A))).

Definition giusti_calderon_zygmund_mean (A : set X) :=
  giusti_calderon_zygmund_integral A / fine (mu A).

Lemma giusti_2_10_cutoff_on (A : set X) (x : X) :
  A x -> giusti_calderon_zygmund_cutoff A x = g x.
Proof. by move=> hx; rewrite /giusti_calderon_zygmund_cutoff; case: pselect. Qed.

Lemma giusti_2_10_cutoff_off (A : set X) (x : X) :
  ~ A x -> giusti_calderon_zygmund_cutoff A x = 0.
Proof. by move=> hx; rewrite /giusti_calderon_zygmund_cutoff; case: pselect. Qed.

Lemma giusti_2_10_cutoff_integral (A : set X) :
  measure_measurable mu A ->
  is_measure_integral mu (real_total_integrand (giusti_calderon_zygmund_cutoff A))
    (giusti_calderon_zygmund_integral A)%:E.
Proof.
move=> hA.
have [v hv] := summable_measurable_zero_extension hMu hA hG.
have hi := (@real_subset_integral_total R X mu A g (giusti_calderon_zygmund_cutoff A)
  v%:E (fun x => @giusti_2_10_cutoff_on A x) (fun x => @giusti_2_10_cutoff_off A x)).1 hv.
have he := measure_lower_integral_unique
  (measure_lower_integral_specification mu (real_total_integrand (giusti_calderon_zygmund_cutoff A)))
  hi.2.2.
by rewrite /giusti_calderon_zygmund_integral he.
Qed.

Lemma giusti_2_10_integral_on_cell (A : set X) :
  measure_measurable mu A ->
  is_measure_subset_integral mu A (real_total_integrand g)
    (giusti_calderon_zygmund_integral A)%:E.
Proof.
move=> hA.
exact: ((@real_subset_integral_total R X mu A g (giusti_calderon_zygmund_cutoff A)
  _ (fun x => @giusti_2_10_cutoff_on A x) (fun x => @giusti_2_10_cutoff_off A x)).2
    (giusti_2_10_cutoff_integral hA)).
Qed.

Lemma giusti_2_10_integral_nonnegative (A : set X) :
  measure_measurable mu A -> 0 <= giusti_calderon_zygmund_integral A.
Proof.
move=> hA; rewrite -lee_fin.
apply: (measure_integral_monotone hMu (@real_total_zero_integral R X mu hMu)
  (giusti_2_10_cutoff_integral hA)).
apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
exists 0%E, (giusti_calderon_zygmund_cutoff A x)%:E; split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
rewrite lee_fin.
case: (pselect (A x))=> hx.
- by rewrite (giusti_2_10_cutoff_on hx); exact: hg.
by rewrite (giusti_2_10_cutoff_off hx).
Qed.

Lemma giusti_2_10_integral_mono (A B : set X) :
  measure_measurable mu A -> measure_measurable mu B -> A `<=` B ->
  giusti_calderon_zygmund_integral A <= giusti_calderon_zygmund_integral B.
Proof.
move=> hA hB hAB; rewrite -lee_fin.
apply: (measure_integral_monotone hMu (giusti_2_10_cutoff_integral hA)
  (giusti_2_10_cutoff_integral hB)).
apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
exists (giusti_calderon_zygmund_cutoff A x)%:E, (giusti_calderon_zygmund_cutoff B x)%:E.
split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
rewrite lee_fin.
case: (pselect (A x))=> hx.
- by rewrite (giusti_2_10_cutoff_on hx) (giusti_2_10_cutoff_on (hAB x hx)).
rewrite (giusti_2_10_cutoff_off hx).
case: (pselect (B x))=> hX.
- by rewrite (giusti_2_10_cutoff_on hX); exact: hg.
by rewrite (giusti_2_10_cutoff_off hX).
Qed.
End Integrals.

Section DyadicMeans.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation I := {ffun 'I_n -> nat}.
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation C := (giusti_calderon_zygmund_cube corner side).
Variable g : E -> R.
Hypotheses (hG : is_measure_summable Leb (real_total_integrand g))
  (hg : forall x, 0 <= g x).
Local Notation J A := (giusti_calderon_zygmund_integral Leb g A).
Local Notation mean A := (giusti_calderon_zygmund_mean Leb g A).

Lemma giusti_2_10_child_mean k (i : I) :
  mean (C k.+1 i) <= (2:R)^+n * mean (C k (giusti_calderon_zygmund_parent k i)).
Proof.
pose A := C k.+1 i.
pose B := C k (giusti_calderon_zygmund_parent k i).
have hA := @giusti_2_10_cell_measurable R n corner side hSide k.+1 i.
have hB := @giusti_2_10_cell_measurable R n corner side hSide k (giusti_calderon_zygmund_parent k i).
have hAB : A `<=` B := @giusti_calderon_zygmund_cube_parent R n corner side hSide k i.
case: (pselect (forall j, (i j < 2^k.+1)%N))=> hI.
- have hVol := @giusti_2_10_child_volume R n corner side hSide k i hI.
  have hP : (0:R) < (2:R)^+n by apply: exprn_gt0; rewrite ltr0n.
  have hAMass := (@giusti_2_10_cell_volume R n corner side hSide k.+1 i hI).2.
  have ha : 0 < fine (Leb A).
    rewrite /A hAMass /=.
    exact: (exprn_gt0 n (giusti_calderon_zygmund_side_positive hSide k.+1)).
  have e : fine (Leb B) = (2:R)^+n * fine (Leb A).
    by rewrite /B hVol /A hAMass -EFinM.
  change (is_true (mean A <= (2:R)^+n*mean B)).
  rewrite /giusti_calderon_zygmund_mean e invfM.
  have -> : (2:R)^+n*(J B * (((2:R)^+n)^-1 * (fine (Leb A))^-1)) =
      (((2:R)^+n)*(((2:R)^+n)^-1))*(J B * (fine (Leb A))^-1) by ring.
  rewrite mulfV ?mul1r 1?lt0r_neq0 //.
  exact: (@ler_wpM2r R (fine (Leb A))^-1 ltac:(by rewrite invr_ge0 ltW) _ _
    (giusti_2_10_integral_mono hLeb hG hg hA hB hAB)).
have e : A=set0 := @giusti_2_10_invalid_cell_empty R n corner side k.+1 i hI.
change (is_true (mean A <= (2:R)^+n*mean B)).
rewrite /giusti_calderon_zygmund_mean e (measure_empty hLeb) /= invr0 mulr0.
apply: mulr_ge0; first by rewrite exprn_ge0 ?ler0n.
apply: divr_ge0.
- exact: (@giusti_2_10_integral_nonnegative R E Leb hLeb g hG hg B hB).
exact: (fine_ge0 (measure_nonnegative hLeb B)).
Qed.
End DyadicMeans.
