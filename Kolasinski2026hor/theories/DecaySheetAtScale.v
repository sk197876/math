(** Kolasiński, Lemma 9.15. Choose the sheets of the canonical
    multiple point map and obtain their count and the two
    conclusions about the weight over the good fibres. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanRectangularAdjoint EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction MeasureAlmostUP MeasureAlmostBasic CountingMeasure NonnegativeSum CoveringFamilyUP CoveringFamilyLaws MetricClosedBalls
  MetricBoundedClosureLaws LipschitzUP InnerNorm NormDifferentialUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.
From Menne2012 Require Import Approximation315Function Lemma57Statement.
From MK2 Require Import Section8LemmaSetting DecaySheetCount DecaySheetSelection DecaySheetComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetAtScale.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation Norm d := (inner_norm (IP d)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation pi := (@grassmann_bundle_point R n k).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variable A : set (X n).
Local Notation X0 := (mk2_8_2_X mu p A Q).
Local Notation f := (@menne_3_15_f R k l mu p q A Q).
Local Notation good := (A `&` (fun z : X n => (p z : X k)) @^-1` X0).

Theorem mk2_9_15_varifold_of_canonical_sheets (r Lip : R) (h : \bar R) :
  0 < r -> 0 <= Lip -> (0 < Q)%N -> mk2_8_2_projections T p q -> is_rectifiable_varifold V ->
  A `<=` menne_cylinder T (0%R:X n) r h -> mk2_8_2_f_requirement mu p q A f ->
  measure_measurable Leb X0 -> is_metric_lipschitz_bound X0 f Lip ->
  exists (B D : J -> set (X k)) (u : J -> X k -> X l),
    let F a := (fun x : X k => (j x+i (u a x):X n)) @` D a in
    let W U := nonnegative_sum setT (fun a => @set_varifold R n k (F a) U) in
    (forall a, D a `<=` B a /\ Leb (B a `\` D a) = 0%E /\ metric_set_bounded (D a) /\ measure_measurable Leb (D a)) /\
    (forall a x, D a x -> norm_differentiable_at (Norm k) (Norm l) setT (u a) x) /\
    (forall a, is_metric_lipschitz_bound setT (u a) Lip) /\
    (forall a x, B a x -> X0 x /\ menne_qpoint_support (f x) (u a x)) /\
    (forall x y, X0 x -> @counting_measure R J [set a | B a x /\ u a x = y] = (menne_multiplicity (f x) y)%:R%:E) /\
    measure_almost_everywhere_on Leb X0 [set x | @counting_measure R J [set a | D a x] = Q%:R%:E] /\
    (forall U, (W U <= measure_restrict V (pi @^-1` (menne_cylinder T (0%R:X n) r h)) U)%E) /\
    measure_measurable mu good /\ varifold_weight W good = mu good.
Proof.
move=> r0 Lip0 Q0 frame rect_V contained fits measured_X0 [_ lip].
have equivalent := @mk2_8_2_X_menne R k l mu T p q r h A Q frame contained Q0.
have inside : X0 `<=` @metric_closed_ball R (X k) (0:X k) r.
  by rewrite equivalent; move=> x [near _].
have bounded_X0 := metric_bounded_subset inside (covering_closed_ball_bounded (0:X k) (ltW r0)).
have lip_matching x y : X0 x -> X0 y -> menne_matching_distance (f x) (f y) <= Lip*mdist x y.
  exact: lip x y.
have [B [D [u [domains [differentiable [extensions [charts counts]]]]]]] :=
  @mk2_9_15_choose_differentiable_sheets R k l Q X0 f Lip measured_X0 bounded_X0 Lip0 lip_matching.
exists B, D, u; split=> //; split=> //; split=> //; split=> //; split=> //; split.
- have count_ae := @mk2_9_15_sheet_count_almost_everywhere R k l Q J X0 f B D u counts
    (fun a => conj (domains a).1 (domains a).2.1).
  apply: (measure_null_subset (euclidean_lebesgue_is_measure R k) _ count_ae)=> x [Xx missing].
  by split=> //; move=> [_ value]; exact: missing value.
exact: (@mk2_9_15_sheet_comparison_on_good_fibres R k l Q J V T p q A B D u (fun _ => Lip) r h
  frame Q0 rect_V contained fits domains extensions charts counts).
Qed.

End DecaySheetAtScale.
