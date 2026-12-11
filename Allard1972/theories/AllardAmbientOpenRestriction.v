(** Allard (1972), 3.1 and 3.5, pp. 429–431. Regard an
    ambient varifold as a varifold on the whole open space,
    and restrict it to an open subset. The whole-space
    identification preserves mass and integral representations. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricSubsetSeparability OpenSubspaceMeasure MeasureUP MeasureBasic
  MeasureRestriction MeasurePushforward RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  CountableLocalFiniteMetricRadon HausdorffMeasure NonnegativeSum MeasureFamilySupremum
  MeasureFamilySupremumUP ExtendedRealBoundsUP CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSeries AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalVarifoldOpenRestriction AllardLocalVarifoldSimilarity AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardFirstVariationLocality AllardRadonMeasures AllardWeakTopology AllardWeakConvergence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AmbientOpenRestriction.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Local Notation all := ([set: X]).
Local Notation H := (@hausdorff_measure R X k).

Definition allard_ambient_as_local (V : set GB -> \bar R) : set (L all) -> \bar R :=
  @open_subspace_measure R GB (pi @^-1` all) V.

Lemma allard_ambient_as_local_ambient (V : set GB -> \bar R) :
  allard_local_to_ambient (allard_ambient_as_local V) = V.
Proof.
rewrite /allard_local_to_ambient /allard_ambient_as_local open_subspace_measure_pushforward.
by rewrite preimage_setT; apply: funext=> A; rewrite /measure_restrict setTI.
Qed.

Theorem allard_ambient_as_local_varifold (V : set GB -> \bar R) :
  is_varifold V -> allard_local_varifold (allard_ambient_as_local V).
Proof.
move=> [measure_V radon_V].
pose S := pi @^-1` all.
pose nu := allard_ambient_as_local V.
have measure_nu : is_measure nu := open_subspace_measure_is_measure S measure_V.
have regular_V := radon_borel_regular measure_V radon_V.
have regular_nu : is_borel_regular_measure nu := open_subspace_borel_regular S measure_V regular_V.
have local : locally_compact [set: L all] := @allard_local_bundle_locally_compact R n k all openT.
have finite_K (K : set (L all)) : compact K -> (nu K < +oo)%E.
  move=> compact_K; rewrite /nu /allard_ambient_as_local /open_subspace_measure.
  apply: (radon_compact_finite radon_V).
  apply: continuous_compact compact_K.
  exact: continuous_subspaceT (@metric_subset_inclusion_continuous R GB S).
have [D [countable_D dense_D]] := @metric_subset_separable R GB S (@grassmann_bundle_separable R n k).
have [C [U [compact_C [open_U [cover_C cover_U]]]]] :=
  @separable_locally_compact_compact_open_cover R (L all) D countable_D dense_D local.
split; first exact: measure_nu.
apply: (@countable_locally_finite_metric_radon R (L all) nu C U measure_nu regular_nu local
  finite_K compact_C cover_C)=> // i.
split; first exact: (open_U i).1.
exact: le_lt_trans (measure_mono measure_nu (open_U i).2) (finite_K _ (compact_C i)).
Qed.

Theorem allard_ambient_as_local_integral (V : set GB -> \bar R) :
  is_integral_varifold V -> is_local_integral_varifold (allard_ambient_as_local V).
Proof.
move=> [is_V [c [E [W [c0 E_rect W_set sum_V]]]]].
split; first exact: allard_ambient_as_local_varifold is_V.
exists c, E; split=> //.
- by move=> i; exact: (E_rect i).1.
- by move=> i K compact_K _; exact: (E_rect i).2 K compact_K.
move=> A; rewrite /allard_ambient_as_local /open_subspace_measure sum_V.
congr (nonnegative_sum _ _); apply: funext=> i; congr (_ * _)%E.
by rewrite (@set_varifold_unique R n k (E i) (W i) (set_varifold (E i)) (W_set i)
  (set_varifold_set_varifold (E_rect i))).
Qed.

Definition allard_ambient_open_restrict (U : set X) (V : set GB -> \bar R) : set (L U) -> \bar R :=
  allard_local_open_restrict (allard_ambient_as_local V).
Arguments allard_ambient_open_restrict U V : clear implicits.

Lemma allard_ambient_open_restrictE (U : set X) (V : set GB -> \bar R) (A : set (L U)) :
  allard_ambient_open_restrict U V A = V (set_val @` A).
Proof. by rewrite /allard_ambient_open_restrict /allard_local_open_restrict allard_ambient_as_local_ambient. Qed.

Lemma allard_ambient_open_restrict_ambient (U : set X) (V : set GB -> \bar R) (A : set GB) :
  allard_local_to_ambient (allard_ambient_open_restrict U V) A = V (A `&` pi @^-1` U).
Proof. by rewrite /allard_ambient_open_restrict allard_local_open_restrict_ambient allard_ambient_as_local_ambient. Qed.

Theorem allard_ambient_open_restrict_varifold (U : set X) (V : set GB -> \bar R) :
  open U -> is_varifold V -> allard_local_varifold (allard_ambient_open_restrict U V).
Proof.
move=> open_U is_V.
exact: (@allard_local_open_restrict_varifold R n k all U (subsetT _) open_U
  (allard_ambient_as_local V) (allard_ambient_as_local_varifold is_V)).
Qed.

Theorem allard_ambient_open_restrict_integral (U : set X) (V : set GB -> \bar R) :
  open U -> is_integral_varifold V -> is_local_integral_varifold (allard_ambient_open_restrict U V).
Proof.
move=> open_U integral_V.
exact: (@allard_local_open_restrict_integral R n k all U (subsetT _) open_U
  (allard_ambient_as_local V) (allard_ambient_as_local_integral integral_V)).
Qed.

Theorem allard_ambient_open_restrict_variation (U : set X) (V : set GB -> \bar R) (K A : set X) :
  open U -> is_varifold V -> compact K -> K `<=` U -> A `<=` interior K ->
  @allard_local_total_first_variation R n k U (allard_ambient_open_restrict U V) A = total_first_variation V A.
Proof.
move=> open_U is_V compact_K K_U A_inside.
pose nu := allard_ambient_open_restrict U V.
have is_nu := allard_ambient_open_restrict_varifold open_U is_V.
rewrite (@allard_local_total_first_variationE R n k U nu is_nu K A compact_K K_U A_inside).
have cut_varifold := @allard_local_base_cut_varifold R n k U nu K is_nu compact_K K_U.
apply: (@allard_first_variation_locality R n k _ V (interior K) cut_varifold is_V (open_interior K) _ A A_inside).
move=> C C_inside.
have C_K : C `<=` pi @^-1` K by move=> z near; exact: interior_subset (C_inside z near).
have C_U : C `<=` pi @^-1` U by move=> z near; exact: K_U _ (C_K z near).
by rewrite (allard_local_base_cut_agreement nu C_K) /nu allard_ambient_open_restrict_ambient (setIidl C_U).
Qed.

Lemma allard_ambient_open_restrict_variation_le (U : set X) (V : set GB -> \bar R) (A : set X) :
  open U -> is_varifold V ->
  (@allard_local_total_first_variation R n k U (allard_ambient_open_restrict U V) A <= total_first_variation V A)%E.
Proof.
move=> open_U is_V.
pose nu := allard_ambient_open_restrict U V.
have is_nu := allard_ambient_open_restrict_varifold open_U is_V.
rewrite /allard_local_total_first_variation.
apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
move=> b [K [[compact_K K_U] ->]].
rewrite /measure_restrict.
have A_K : interior K `&` A `<=` interior K by move=> x [inside _].
rewrite -(@allard_local_total_first_variationE R n k U nu is_nu K (interior K `&` A) compact_K K_U A_K).
rewrite (@allard_ambient_open_restrict_variation U V K (interior K `&` A) open_U is_V compact_K K_U A_K).
by apply: total_first_variation_mono=> x [_ Ax].
Qed.

Theorem allard_ambient_open_restrict_weak (U : set X) (V_ : nat -> set GB -> \bar R) (V : set GB -> \bar R) :
  open U -> (forall j, is_varifold (V_ j)) -> is_varifold V ->
  (forall f, @compactly_supported_continuous_functions R GB f ->
    (fun j => (radon_value (V_ j) f : R^o)) @ \oo --> (radon_value V f : R^o)) ->
  forall f, @compactly_supported_continuous_functions R (L U) f ->
    (fun j => (radon_value (allard_ambient_open_restrict U (V_ j)) f : R^o)) @ \oo -->
      (radon_value (allard_ambient_open_restrict U V) f : R^o).
Proof.
move=> open_U is_V_ is_V tests.
have weak := (@allard_2_6_2_b R GB V_ V).2 tests.
have radon_app (W : set GB -> \bar R) : is_varifold W -> is_allard_radon_measure W.
  by move=> [measure regular]; exact: allard_2_6_2_federer_to_allard measure regular.
have radon_res (W : set (L U) -> \bar R) : allard_local_varifold W -> is_allard_radon_measure W.
  by move=> [measure regular]; exact: allard_2_6_2_federer_to_allard measure regular.
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have [F [countable_F dense_F]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R n k).
have [lower upper] := (@allard_2_6_2_c R GB D countable_D dense_D (@grassmann_bundle_locally_compact R n k)
  V_ V (fun j => radon_app _ (is_V_ j)) (radon_app _ is_V)).1 weak.
pose restrict := @allard_ambient_open_restrict U.
have radon_restrict W hW := radon_res (restrict W) (allard_ambient_open_restrict_varifold open_U hW).
apply: (@allard_2_6_2_b R (L U) (fun j => restrict (V_ j)) (restrict V)).1.
apply: (@allard_2_6_2_c R (L U) F countable_F dense_F (@allard_local_bundle_locally_compact R n k U open_U)
  (fun j => restrict (V_ j)) (restrict V) (fun j => radon_restrict _ (is_V_ j)) (radon_restrict _ is_V)).2.
split.
- move=> G open_G.
  have open_base : open (pi @^-1` U).
    exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) _ open_U).
  have open_image : open ((set_val : L U -> GB) @` G) := metric_subset_open_image open_base open_G.
  rewrite /restrict allard_ambient_open_restrictE.
  rewrite (funext (fun j => @allard_ambient_open_restrictE U (V_ j) G)).
  exact: lower _ open_image.
- move=> C compact_C.
  have compact_image : compact ((set_val : L U -> GB) @` C).
    apply: continuous_compact compact_C.
    exact: continuous_subspaceT (@metric_subset_inclusion_continuous R GB (pi @^-1` U)).
  rewrite /restrict allard_ambient_open_restrictE.
  rewrite (funext (fun j => @allard_ambient_open_restrictE U (V_ j) C)).
  exact: upper _ compact_image.
Qed.

End AmbientOpenRestriction.
