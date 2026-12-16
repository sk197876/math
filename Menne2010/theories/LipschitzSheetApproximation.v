(** Menne (2010), proof of Theorem 2.5(2), pp. 375–376.
    Work at a common density and differentiation point for the
    countable family of sheets. Use exactly the sheets defined at
    that point to form the affine model on increments. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanApproximateContext EuclideanClosedBallVolume EuclideanNoncenteredVitali
  ApproximateDifferential
  ApproximateDifferentialUP ApproximateDifferentialAffine
  LipschitzUP LipschitzRestrictionDifferentiability PartialFunctionUP
  CenteredBallRelations CenteredNullSetDensity MeasureSetDensity
  DensityMeasurableSets EuclideanZeroDensityUnion MeasureUP MeasureAlmostUP
  MeasureAlmostBasic CountingMeasure.
From Menne2010 Require Import MultiplePoints MatchingMetric ActiveSheetCount
  AffineMultiplePoints CoincidentSheetDifferentials SheetAffineApproximation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LipschitzSheetApproximation.
Variables (R : realType) (n m Q : nat) (I : countType).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n.+1)].
Local Notation Y := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R n.+1).
Local Notation V := (@centered_closed_ball_relation R X).
Local Notation L := (Hom (R_n R n.+1) (R_n R m)).
Variables (D : set X) (f : X -> menne_multiple_point_space Y Q).
Variables (A : I -> set X) (F : I -> X -> Y).
Local Notation active x := [set i | A i x].
Hypotheses (measurable_D : measure_measurable mu D)
  (measurable_A : forall i, measure_measurable mu (A i))
  (lipschitz_A : forall i, is_metric_lipschitz (A i) (F i)).
Hypothesis counts : forall x, D x -> forall y,
  @counting_measure R I [set i | A i x /\ F i x = y] =
  (menne_multiplicity (f x) y)%:R%:E.

Local Lemma active_image (e : 'I_Q -> I) :
  injective e ->
  forall x, D x -> (forall j, A (e j) x) -> active x = e @` setT.
Proof.
move=> inj_e x hx all_A.
have [d [inj_d [active_d _]]] := menne_active_sheet_count (counts hx).
have inside j : exists k, d k = e j.
  have hd : active x (e j) := all_A j.
  rewrite active_d in hd.
  by have [k _ he] := hd; exists k.
have [g hg] := choice inside.
have inj_g : injective g.
  move=> i j eq; apply: inj_e.
  by rewrite -(hg i) -(hg j) eq.
have [g_inv _ g_right] := injF_bij inj_g.
apply/seteqP; split=> i.
- rewrite active_d=> [[j _ <-]].
  exists (g_inv j)=> //.
  by rewrite -(hg (g_inv j)) g_right.
- by move=> [j _ <-]; exact: all_A.
Qed.

Theorem menne_sheet_approximate_affine_formula :
  measure_almost_everywhere_on mu D [set a |
    exists (e : 'I_Q -> I) (D_F : 'I_Q -> L),
      injective e /\ active a = e @` setT /\
      (forall j, has_approximate_differential NY (A (e j)) (F (e j)) a (D_F j)) /\
      menne_equal_base_linear_parts (fun j => F (e j) a) D_F /\
      menne_approximate_affine_model D f a
        (menne_affine_multiple_point (fun j => F (e j) a) D_F)].
Proof.
pose hmu := euclidean_lebesgue_is_measure R n.+1.
pose diff i := [set a | A i a ->
  exists H : L, has_approximate_differential NY (A i) (F i) a H].
have local_diff i : measure_almost_everywhere mu (diff i).
  have h := (measure_almost_everywhere_on_implication _ _ _).1
    (federer_3_1_7 (measurable_A i) (lipschitz_A i)).
  apply: (measure_almost_everywhere_mono hmu _ h)=> a at_a ha.
  have [H [hH _]] := at_a ha.
  exists H; exact: (approximate_differential_graph hNY (A i) (F i) a H).1 hH.
have all_diff : measure_almost_everywhere mu (\bigcap_i diff i).
  by apply: (measure_almost_everywhere_countable hmu (countableP _))=> i _.
pose same (p : I * I) := [set a |
  A p.1 a /\ A p.2 a /\ F p.1 a = F p.2 a ->
  forall H K : L, has_approximate_differential NY (A p.1) (F p.1) a H ->
    has_approximate_differential NY (A p.2) (F p.2) a K -> H = K].
have all_same : measure_almost_everywhere mu (\bigcap_p same p).
  apply: (measure_almost_everywhere_countable hmu (countableP _))=> [[i j]] _.
  apply: (measure_almost_everywhere_on_implication _ _ _).1.
  exact: (menne_coincident_sheet_differentials
    (measurable_A i) (measurable_A j) (lipschitz_A i) (lipschitz_A j)).
have almost_dense := (measure_almost_everywhere_on_implication _ _ _).1
  ((density_complement_zero_points_conclusions D
    (euclidean_approximate_context R n.+1)).2.2.2.1 measurable_D).
apply: (measure_almost_everywhere_on_implication _ _ _).2.
apply: (measure_almost_everywhere_mono hmu _
  (measure_almost_everywhere_and hmu all_diff
    (measure_almost_everywhere_and hmu all_same almost_dense))).
move=> a [diff_a [same_a dense_a]] ha.
have [e [inj_e [e_active _]]] := menne_active_sheet_count (counts ha).
have at_base j : A (e j) a.
  change (active a (e j)); by rewrite e_active; exists j.
have derivatives j := diff_a (e j) Logic.I (at_base j).
have [D_F hDF] := choice derivatives.
exists e, D_F; split=> //; split=> //; split=> //; split.
- move=> i j eq.
  exact: (same_a (e i,e j) Logic.I (conj (at_base i) (conj (at_base j) eq))
    (D_F i) (D_F j) (hDF i) (hDF j)).
- have puncture : partial_function_graph (measure_set_density mu V [set a]) a 0%E.
    apply: (@centered_null_set_density_zero R X mu [set a] a hmu _
      (positive_euclidean_singleton_null a)).
    move=> x r hr; split; first exact: euclidean_closed_ball_positive.
    by rewrite (euclidean_closed_ball_normalized_volume x (ltW hr)) fin_numE.
  have e_puncture : (~` [set x | D x /\ x != a]) = (~` D) `|` [set a].
    apply/seteqP; split=> x /=.
    * move=> hn; case: (pselect (D x))=> [hx|hnx]; last by left.
      right; case: (eqVneq x a)=> // hne.
      by exfalso; apply: hn; split.
    * by move=> [hn|->] [hx hne]; [apply: hn | rewrite eqxx in hne].
  have hd := euclidean_zero_density_union (dense_a ha) puncture.
  rewrite -e_puncture in hd.
  apply: (menne_affine_model_from_sheets ha hd hDF)=> x hx hxA.
  have hx_image := active_image inj_e hx hxA.
  apply: menne_qpoint_ext=> y.
  have h := counts hx y.
  change (@counting_measure R I [set i | active x i /\ F i x = y] =
    (menne_multiplicity (f x) y)%:R%:E) in h.
  rewrite hx_image (menne_sheet_tuple_count (F ^~ x) y inj_e) in h.
  by case: h=> /eqP; rewrite eqr_nat=> /eqP <-.
Qed.

End LipschitzSheetApproximation.
