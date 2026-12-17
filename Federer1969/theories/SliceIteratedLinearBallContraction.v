(** Federer (1969), 4.3.5, p. 442: approximation of the closed
    ball in the first factor of the contraction identity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps AlternatingForms
  CurrentSpaces CurrentDegreeTransport CurrentEuclideanLinearSmooth
  CurrentCoefficientNorms CurrentFlatNorm CurrentFlatSequenceLimitUP
  CurrentFlatSequenceLimits FlatCurrentsUP SmoothCompactSet
  MapSliceBallForm MapSliceImage MapSliceCurrent MapSliceTopAction
  MapSliceContinuity MapSliceFormLimit MapSliceSmoothLimit SlicePropertiesIntegral
  SlicePropertiesImageApproximation SliceRectifiableTestBaire
  SliceIteratedProductForm SliceIteratedCutoffForms SliceIteratedTopTests
  SliceIteratedLinearContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [slice_iterated_bounded_scalar_volume]: the bound on
    the normalized volume factors in Federer 4.3.5, p. 442.
    Supporting comass estimate from 4.3.1, p. 437. *)
Local Lemma slice_iterated_bounded_scalar_volume (R : realType)
    (h2 : (1 + 1 : R) != 0) d (c : R_n R d -> R) b :
  (forall x, `|c x| <= b) ->
  forall x, @current_form_comass R h2 d d (slice_scalar_volume_form h2 c x) <= b.
Proof.
move=> hC x.
rewrite /slice_scalar_volume_form
  (real_seminorm_scale (@current_form_comass_real_norm R h2 d d).1).
apply: le_trans _ (hC x).
rewrite -[in leRHS](mulr1 `|c x|).
exact: (ler_wpM2l (normr_ge0 _) (@map_slice_volume_form_comass R h2 d)).
Qed.

Section SliceIteratedLinearBallContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation HN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Full d := (fun _ : X d => True).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (Norm d) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variable K : smooth_compact_set (HN N) U.
Variable h : Hom (X N) (X (n + v)).
Local Notation p := (@euclidean_first_block_map R n v).
Local Notation q := (@euclidean_last_block_map R n v).
Local Notation f := (hom_comp p h).
Local Notation g := (hom_comp q h).
Local Notation smooth s := (current_euclidean_linear_smooth s hU).
Local Notation lip s := (map_slice_smooth_local_lipschitz (smooth s)).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation FlatK d := (@is_flat_current_supported_in R h2 N d U hU K).
Local Notation tr a b := (@current_degree_transport R h2 N U hU a b).
Local Notation D d := (@current_test_space R h2 d (Full d) (hFull d) d).
Local Notation tv d := (@current_test_value R h2 d (Full d) (hFull d) d).
Local Notation Ctr d j s T hT := (@map_slice_form_contraction R h2
  N d j U hU s%function (lip s%function) T hT).
Local Notation FK d := (@current_flat_norm R h2 N d U hU K).
Local Notation Conv := (@is_current_flat_sequence_limit R h2 N k U hU K).
Local Notation Transport T := (tr (k + v + n) (k + (n + v))
  (@slice_iterated_degree n v k) T).

(** Source for [slice_iterated_flatK_transport]: the degree
    identification of the joint-slice input in Federer 4.3.5,
    p. 442, retains the same flat support index. *)
Lemma slice_iterated_flatK_transport a b (e : a = b) (T : C a) :
  FlatK a T -> FlatK b (tr a b e T).
Proof. by case: b / e. Qed.

(** Source for [slice_iterated_linear_ball_contraction]: the
    contraction identity of Federer 4.3.5, p. 442, for a ball in
    the first factor and a smooth test in the second factor.
    The ball is obtained by the pointwise compact cutoffs in the
    form-continuity assertion of 4.3.1, p. 436. *)
Lemma slice_iterated_linear_ball_contraction (T : C (k + v + n))
    (hTK : FlatK (k + v + n) T) (hT : flat (k + v + n) T)
    (y : X n) r (zeta : D v)
    (hS : flat (k + v) (Ctr n (k + v) f T hT (map_slice_ball_form h2 y r))) :
  Ctr v k g (Ctr n (k + v) f T hT (map_slice_ball_form h2 y r)) hS (tv v zeta) =
  Ctr (n + v) k h (Transport T)
    (map_slice_flat_degree_transport (@slice_iterated_degree n v k) hT)
    (slice_iterated_block_form h2 (map_slice_ball_form h2 y r) (tv v zeta)).
Proof.
pose A := map_slice_ball_form h2 y r.
pose J := Transport T.
pose hJ := map_slice_flat_degree_transport (@slice_iterated_degree n v k) hT.
have hJK : FlatK (k + (n + v)) J.
  exact: slice_iterated_flatK_transport hTK.
have [a [eta [hRange [hBaire [hEventually hEta]]]]] :=
  @slice_iterated_compact_ball_form_approximation R h2 n y r.
have hZ := slice_rectifiable_test_form_baire zeta.
have [hB hBVal] := slice_iterated_top_test_scalar zeta.
pose b := fun z => slice_iterated_top_form_coefficient (tv v zeta z).
have [B [hB0 hB1]] := hB.2.
pose Qi i := Ctr n (k + v) f T hT (tv n (eta i)).
pose Q := Ctr n (k + v) f T hT A.
have hQiK i : FlatK (k + v) (Qi i).
  exact: (@federer_4_3_1_flat R h2 N n U hU f (lip f) (k + v) K T hT
    (tv n (eta i)) (slice_rectifiable_test_form_baire (eta i)) hTK).
have hQK : FlatK (k + v) Q.
  exact: (@federer_4_3_1_flat R h2 N n U hU f (lip f) (k + v) K T hT A
    (@map_slice_ball_form_baire R h2 n y r) hTK).
pose hQi i : flat (k + v) (Qi i) := ex_intro _ K (hQiK i).
pose E i := Ctr v k g (Qi i) (hQi i) (tv v zeta).
pose P i := slice_iterated_block_form h2 (tv n (eta i)) (tv v zeta).
pose P0 := slice_iterated_block_form h2 A (tv v zeta).
have hEp i : E i = Ctr (n + v) k h J hJ (P i).
  have [omega hOmega] := slice_iterated_test_product (eta i) zeta.
  rewrite /P -hOmega.
  exact: (@slice_iterated_linear_contraction R h2 N n v k U hU h T hT
    (eta i) zeta omega hOmega (hQi i)).
have hAB : is_map_slice_bounded_baire_form h2 A := @map_slice_ball_form_baire R h2 n y r.
have hConvQi : forall e, 0 < e -> exists I, forall i, (I <= i)%N ->
    (FK (k + v) (Qi i - Q) < e%:E)%E.
  apply: (@federer_4_3_1_form_continuity R h2 N n (k + v) U hU f
    (lip f) K T hTK hT (fun i => tv n (eta i)) A).
  - by move=> i; exact: slice_rectifiable_test_form_baire.
  - exact: hAB.
  - move=> z _ e he; have [I hI] := hEventually z; exists I=> i hi.
    have hVal : tv n (eta i) z = A z.
      by rewrite hEta /A slice_iterated_ball_formE /slice_scalar_volume_form (hI i hi).
    by rewrite hVal subrr (real_seminorm_zero (@current_form_comass_real_norm R h2 n n).1).
  - exists 1=> i z _; rewrite hEta.
    apply: slice_iterated_bounded_scalar_volume=> x.
    by move: (hRange i x)=> /andP [hx0 hx1]; rewrite ger0_norm.
have hE : Conv E (Ctr v k g Q hS (tv v zeta)).
  move=> e he.
  have [I hI] := @federer_4_3_1_flat_continuity R h2 N v k U hU g
    (lip g) K Qi Q hQiK hQK hQi hS (tv v zeta) hZ hConvQi e he.
  exists I=> i hi; exact: slice_flat_norm_swap (hI i hi).
have hPi i : is_map_slice_bounded_baire_form h2 (P i).
  rewrite /P hEta hBVal slice_iterated_block_scalar_volume.
  exact: (@slice_scalar_volume_form_baire R h2 (n + v) _
    (slice_iterated_bounded_baire_block_product (hBaire i) hB)).
have hP0 : is_map_slice_bounded_baire_form h2 P0.
  rewrite /P0 /A slice_iterated_ball_formE hBVal slice_iterated_block_scalar_volume.
  exact: (@slice_scalar_volume_form_baire R h2 (n + v) _
    (slice_iterated_bounded_baire_block_product (slice_iterated_ball_indicator_baire _ _) hB)).
have hPConv : forall e, 0 < e -> exists I, forall i, (I <= i)%N ->
    (FK k (Ctr (n + v) k h J hJ (P i) - Ctr (n + v) k h J hJ P0) < e%:E)%E.
  apply: (@federer_4_3_1_form_continuity R h2 N (n + v) k U hU h
    (lip h) K J hJK hJ P P0 hPi hP0).
  - move=> w _ e he; have [I hI] := hEventually (p w); exists I=> i hi.
    have hVal : P i w = P0 w.
      rewrite /P /P0 /A hEta slice_iterated_ball_formE hBVal
        !slice_iterated_block_scalar_volume /slice_scalar_volume_form.
      by rewrite (hI i hi).
    by rewrite hVal subrr
      (real_seminorm_zero (@current_form_comass_real_norm R h2 (n + v) (n + v)).1).
  - exists B=> i w _.
    rewrite /P hEta hBVal slice_iterated_block_scalar_volume.
    apply: slice_iterated_bounded_scalar_volume=> w0.
    move: (hRange i (p w0))=> /andP [h0 h1].
    rewrite normrM (ger0_norm h0).
    have hProduct := ler_wpM2r (normr_ge0 (b (q w0))) h1.
    rewrite mul1r in hProduct.
    exact: (le_trans hProduct (hB1 (q w0))).
apply: (current_flat_sequence_limit_unique hE).
move=> e he; have [I hI] := hPConv e he.
exists I=> i hi; rewrite hEp.
exact: slice_flat_norm_swap (hI i hi).
Qed.

End SliceIteratedLinearBallContraction.
