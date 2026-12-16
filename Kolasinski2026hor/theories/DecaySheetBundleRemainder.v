(** Kolasiński, Lemmas 9.15 and 9.18. On a finite ambient cut,
    the sum of the sheet varifolds is the restriction to the good
    fibres. This identifies the remaining first variation on the bundle. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric HausdorffMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasureSum MeasurePushforward NonnegativeSum NonnegativeSumSupport
  TopologicalBorel BorelRegularMeasureUP RadonBorelRegularity
  BorelRegularFiniteRestriction FiniteBorelMeasureAgreement RegularMeasurePushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetBundleRemainder.
Variables (R : realType) (n k : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation H := (@hausdorff_measure R X k).
Variable V : set GB -> \bar R.
Variables (F : J -> set X) (G : set X).
Local Notation sheet j := (@set_varifold R n k (F j)).
Local Notation W := (fun A : set GB => nonnegative_sum setT (fun j => sheet j A)).
Local Notation fibre := (pi @^-1` G).

Theorem mk2_9_15_sheet_varifold_is_good_fibre_restriction :
  is_varifold V -> (V setT < +oo)%E ->
  (forall j, @is_locally_rectifiable_set R n k (F j)) -> (forall j, F j `<=` G) ->
  (forall A, (W A <= V A)%E) -> measure_measurable (varifold_weight V) G ->
  varifold_weight W G = varifold_weight V G ->
  measure_measurable V fibre /\ W = measure_restrict V fibre.
Proof.
move=> is_V finite_V rect_F in_G ordered measured_G equal_weights.
have measure_V := varifold_measure is_V.
have regular_V := radon_borel_regular measure_V (varifold_radon is_V).
have is_sheet j : is_varifold (sheet j) := set_varifold_is_varifold (rect_F j).
have measure_sheet j := varifold_measure (is_sheet j).
have regular_sheet j := radon_borel_regular (measure_sheet j) (varifold_radon (is_sheet j)).
have sum_W : is_measure_sum setT (fun j => sheet j) W by move=> B.
have measure_W := @measure_sum_is_measure R GB J setT (fun j => sheet j) W (fun j _ => measure_sheet j) sum_W.
have regular_W : @is_borel_regular_measure R GB W.
  constructor.
  - move=> O open_O; apply: (@measure_sum_measurable R GB J setT (fun j => sheet j) W O
      (fun j _ => measure_sheet j) sum_W)=> j _.
    exact: (borel_regular_open_measurable (regular_sheet j) open_O).
  move=> B.
  case: (pselect (exists j : J, setT j))=> [inhabited|empty].
  - have hull j : exists K, B `<=` K /\ borel_set K /\ sheet j B = sheet j K.
      exact: borel_regular_cover (regular_sheet j) B.
    have [K data] := choice hull.
    pose L := \bigcap_j K j.
    have B_L : B `<=` L by move=> z Bz j _; exact: (data j).1 z Bz.
    exists L; split=> //; split.
    - apply: (@borel_set_countable_intersection GB J setT K (countableP _) inhabited)=> j _.
      exact: (data j).2.1.
    apply: nonnegative_sum_ext=> j _.
    apply/eqP; rewrite eq_le (measure_mono (measure_sheet j) B_L) /= (data j).2.2.
    exact: (@measure_mono R GB (sheet j) (measure_sheet j) L (K j) (fun z hz => hz j Logic.I)).
  exists setT; split; first exact: subsetT _.
  split; first exact: open_borel_set openT.
  apply: nonnegative_sum_ext=> j _; exfalso; apply: empty; by exists j.
have measured_fibre := @regular_measure_pushforward_measurable_preimage R GB X V measure_V
  (borel_regular_is_regular measure_V regular_V) pi G finite_V measured_G.
have finite_fibre := le_lt_trans (measure_mono measure_V (subsetT fibre)) finite_V.
have regular_cut := @borel_regular_finite_measurable_restriction R GB V measure_V regular_V fibre
  measured_fibre finite_fibre.
have supported B : W B = W (fibre `&` B).
  apply: nonnegative_sum_ext=> j _.
  rewrite /set_varifold; congr (H _).
  apply/seteqP; split=> z [Fz [P [at_z yes]]]; split=> //; exists P; split=> //.
  - by split; first exact: in_G j z Fz.
  exact: yes.2.
have dominates B : (W B <= measure_restrict V fibre B)%E.
  by rewrite (supported B) /measure_restrict; exact: ordered.
have total : W setT = measure_restrict V fibre setT.
  by rewrite (supported setT) /measure_restrict setIT; exact: equal_weights.
split; first exact measured_fibre.
apply: (@finite_dominated_borel_regular_measures_agree R GB W (measure_restrict V fibre)
  measure_W (measure_restrict_is_measure measure_V fibre) regular_W regular_cut dominates total).
by rewrite /measure_restrict setIT.
Qed.

End DecaySheetBundleRemainder.
