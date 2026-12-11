(** Giusti (2003), Theorem 10.3. On a disjoint refinement of
    the finite cover, collect the local weak derivative
    representatives and sum their quadratic moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction EllipticFiniteTestIntegrals
  MeasurableFunctionUP MeasurableTotalBasic TotalScalarLpUP TotalScalarMeasurability
  TotalScalarCutoff DaniellSpaceEmbedding RealNormUP NormMetric
  RealPower RealPowerNaturalHausdorff SummableRealFunctionUP.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import BoundaryCoverCutoffL2.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCoverSquareRepresentative.
Variables (R : realType) (X : choiceType) (J : finType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set X.
Variables (C P : J -> set X).
Hypotheses (hCU : forall i, C i `<=` U) (hCP : forall i, C i `<=` P i)
  (hCM : forall i, measure_measurable mu (C i))
  (hDisj : forall i j, i != j -> forall x, C i x -> ~ C j x)
  (hCover : U `<=` \bigcup_i C i).
Local Notation nu := (measure_restrict mu U).
Local Notation hn := (measure_restrict_is_measure hm U).
Local Notation LP gamma f := (total_scalar_lp gamma (2:R)%:E f).
Local Notation I gamma g a := (is_measure_integral gamma (real_total_integrand g) a%:E).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable f : J -> X -> R.
Local Notation cut i := (total_scalar_cutoff (C i) (f i)).

Theorem giusti_10_3_square_representative_from_cover (a : J -> R) :
  (forall i, LP (measure_restrict mu (P i)) (f i) /\
    I (measure_restrict mu (P i)) (fun x => (f i x)^+2) (a i)) ->
  exists w : X -> R, LP nu w /\ (forall i x, C i x -> w x=f i x) /\
    exists b, I nu (fun x => (w x)^+2) b /\ 0 <= b <= \sum_i a i.
Proof.
move=> hF.
pose w x := \sum_(i : J) cut i x.
have hEach i := @giusti_10_3_cover_cell_cutoff_ltwo R X mu hm U (P i) (C i)
  (@hCU i) (@hCP i) (hCM i) (f i) (a i) (hF i).1 (hF i).2.
have [r hr] := choice (fun i => (hEach i).2).
have hW i x (hx : C i x) : w x = f i x.
  rewrite /w (bigD1 i) //= total_scalar_cutoff_on // big1 ?addr0 //.
  move=> j hj; apply: total_scalar_cutoff_off.
  exact: (@hDisj i j ltac:(by rewrite eq_sym) x hx).
have hS := @elliptic_finite_test_integrals_sum R X nu hn J
  (fun i x => (cut i x)^+2) r (fun i => (hr i).1).
have hSq x (hx : U x) : (w x)^+2 = \sum_(i : J) (cut i x)^+2.
  have [i _ hi] := @hCover x hx.
  rewrite (@hW i x hi) (bigD1 i) //= total_scalar_cutoff_on // big1 ?addr0 //.
  move=> j hj; rewrite total_scalar_cutoff_off ?expr0n //.
  exact: (@hDisj i j ltac:(by rewrite eq_sym) x hi).
have hB : I nu (fun x => (w x)^+2) (\sum_i r i).
  apply: (@measure_integral_almost_equal R X nu hn _ _ _ hS).
  apply: (@measure_almost_everywhere_mono R X nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R X mu hm U))=> x hx.
  exists (((w x)^+2)%:E); rewrite !real_total_integrand_graph.
  by rewrite hSq.
have h0 : 0 <= \sum_i r i by apply: sumr_ge0=> i _; exact: (andP (hr i).2).1.
have hWm : is_measure_measurable_function nu (total_scalar_function w).
  have hL := @total_scalar_measurable_lattice R X nu hn.
  have h := @lattice_finite_sum_member R X _ hL J (enum J)
    (fun i => cut i) (@measurable_total_constant R X ST nu hn 0) (fun i _ => (hEach i).1).
  have e : (fun x => \sum_(i <- enum J) cut i x) = w.
    by apply: funext=> x; rewrite /w big_enum.
  by rewrite e in h.
have eh : (fun x => real_power (`|w x|) 2) = fun x => (w x)^+2.
  by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
have hi : I nu (fun x => real_power (`|w x|) 2) (\sum_i r i) by rewrite eh.
have [hWlp _] := @gt_scalar_lp_of_power R X nu hn 2 w _ ltac:(by rewrite ler1n) h0 hWm hi.
exists w; split=> //; split; first exact: hW.
exists (\sum_i r i); split=> //.
rewrite h0; apply: ler_sum=> i _.
exact: (andP (hr i).2).2.
Qed.
End BoundaryCoverSquareRepresentative.
