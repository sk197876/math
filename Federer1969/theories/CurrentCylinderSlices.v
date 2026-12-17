(** Federer (1969), 4.3.15, p. 455. The original slice
    of a positive-degree locally rectifiable cylinder exists
    at every height and is the translate of its section at zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanAdditiveGroup RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness LipschitzUP MetricClosedBalls EuclideanNormClosedBalls
  EuclideanLebesgueDimensions EuclideanNoncenteredVitali RectifiableFibreImageConverse
  MeasureUP MeasureAlmostUP MeasureAlmostBasic CurrentSpaces CurrentTranslations
  CurrentPushforwardMapAgreement FlatCurrentsUP FlatCurrentUnion IntegralCurrentClassesUP IntegralCurrentLocalClasses
  IntegralCurrentUnionInclusions
  MapSliceDefinition MapSliceExistence MapSliceLocalFlat SliceIntegralClasses
  SliceAffineSimilarity SliceScalarLocalAffine SliceLocalFibreSupport CurrentConeCompactGerm
  CurrentOrientedCylinder CurrentCylinderMaps CurrentCylinderSliceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderSlices.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation Flat j := (@is_flat_current R h2 n j (U n) (hU n)).
Local Notation LFlat j := (@is_locally_flat_current R h2 n j (U n) (hU n)).
Local Notation Rect j := (@is_rectifiable_current R h2 n (U n) (hU n) j).
Local Notation LRect j := (@is_locally_rectifiable_current R h2 n (U n) (hU n) j).
Local Notation E := (@euclidean_one_embed R).
Local Notation tcoord := (@euclidean_one_project R).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R 1).
Local Notation m := (k+1)%N.
Variable u : X n.
Hypothesis hu : N n u = 1.
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation tau j t := (@current_translation_pushforward R h2 n j (t*:u)).

Local Notation hHeight := (@current_cylinder_height_locally_lipschitz R n u hu).
Local Notation At T hT y Z := (@is_map_slice_local_at R h2 n 1 k (U n) (hU n)
  F hHeight T hT y Z).
Local Notation Sh T hT y := (@map_slice_local R h2 n 1 k (U n) (hU n)
  F hHeight T hT y).

Local Lemma cylinder_translation_affine j t (T : C j) :
  @slice_affine_similarity_push R n 1 (t*:u) h2 ltr01 j T = tau j t T.
Proof.
rewrite /slice_affine_similarity_push /current_translation_pushforward.
apply: current_pushforward_map_agreement=> x _.
by rewrite /slice_affine_similarity /euclidean_translation scale1r addrC.
Qed.

(** Under the source translation by t*u, the height map
    increases by t. The positive affine change of variables
    in the compact ball action of 4.3.1, pp. 435–437,
    gives the stated covariance in Federer 4.3.15, p. 455. *)
Lemma current_cylinder_slice_translate (T : C m) (hT : LFlat m T) :
  @is_oriented_current_cylinder R h2 n m u T ->
  forall s t (Z : C k), At T hT (E s) Z -> At T hT (E (s+t)) (tau k t Z).
Proof.
move=> hC s t Z hZ.
have hMap x : F (@slice_affine_similarity R n 1 (t*:u) x) =
    @slice_affine_similarity R 1 1 (E t) (F x).
  rewrite /slice_affine_similarity !scale1r [(x+t*:u)]addrC.
  change (E (f (@current_cylinder_addition R n u t x)) = E (f x)+E t).
  rewrite (@current_cylinder_height_addition R n u hu t x).
  by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE addrC.
have hPush : @slice_affine_similarity_push R n 1 (t*:u) h2 ltr01 m T = T.
  by rewrite cylinder_translation_affine hC.2.
have h := @slice_scalar_local_at_affine R h2 n k 1 1 ltr01 ltr01
  (E t) (t*:u) F F hHeight
  hHeight hMap T hT T hT hPush (E s) Z hZ.
have e : @slice_affine_similarity R 1 1 (E t) (E s) = E (s+t).
  rewrite /slice_affine_similarity scale1r.
  by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
by rewrite e cylinder_translation_affine in h.
Qed.

(** Local rectifiability of the original slices at almost every
    height, by Federer 4.3.6, p. 443, and the compact
    localization of 4.1.24, p. 381. Use a countable union of
    null exceptions for the compact exhaustion of the source. *)
Lemma current_cylinder_locally_rectifiable_slices_almost (T : C m)
    (hT : LFlat m T) :
  LRect m T ->
  measure_almost_everywhere Leb [set y : X 1 |
    At T hT y (Sh T hT y) /\ LRect k (Sh T hT y)].
Proof.
move=> hR.
pose K i := @metric_closed_ball R (M n) 0 (i%:R).
have hK i : compact (K i) := @euclidean_norm_closed_ball_compact R n 0 (i%:R).
have [Q hQ] := choice (fun i =>
  @current_locally_rectifiable_compact_agreement R h2 n m (hU n) T (K i) hR (hK i)).
pose hF i := (rectifiable_current_is_flat_finite_mass (hQ i).1).1.
pose hLS i := @map_slice_flat_locally_flat R h2 n (U n) (hU n) m (Q i) (hF i).
pose S i y := @map_slice R h2 n 1 k (U n) (hU n)
  F hHeight (Q i) (hF i) y.
pose P i := [set y : X 1 | At (Q i) (hLS i) y (S i y) /\ Rect k (S i y)].
have hGood i : measure_almost_everywhere Leb (P i).
  have [_ hRectSlice _] := @federer_4_3_6 R h2 n 1 (U n) (hU n) F
    hHeight k (Q i) (hF i).
  have hRect := hRectSlice (hQ i).1.
  have hEx := @map_slice_exists_almost R h2 n 1 k (U n) (hU n) F
    hHeight (Q i) (hF i).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hEx hRect)).
  move=> y [hy hS]; split; last exact hS.
  exact: (@federer_4_3_1_slice_locally_flat_agreement R h2 n 1 k (U n) (hU n)
    F hHeight (Q i) (hF i) (hLS i) y (S i y) hy).1.
have hAll := @measure_almost_everywhere_countable R (X 1) nat Leb
  hLeb setT P (countableP _) (fun i _ => hGood i).
have hAt := @federer_4_3_1_slice_locally_flat R h2 n 1 k (U n) (hU n)
  F hHeight T hT.
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hAt hAll)).
move=> y [[hy _] hQi]; split; first exact hy.
move=> x _.
pose i := Num.bound (N n x).
have hx : K i x.
  rewrite /K euclidean_norm_closed_ballE.
  change (is_true (N n (x-0) <= i%:R)); rewrite subr0.
  exact: (ltW (archi_boundP (inner_norm_nonnegative (@euclidean_inner_productP R n) x))).
have hD : LFlat m (T-Q i).
  rewrite -scaleN1r addrC; exact: locally_flat_current_linear_combination (hLS i) hT.
have [hSlice hRect] := hQi i Logic.I.
have hDS := @slice_local_at_difference R h2 n 1 k F hHeight
  T (Q i) hT (hLS i) hD y (Sh T hT y) (S i y) hy hSlice.
have hSupport := @slice_local_fibre_support R h2 n 1 k F hHeight
  (T-Q i) hD y (Sh T hT y-S i y) hDS.
exists (S i y); split=> // hz.
exact: (hQ i).2 x hx (hSupport x hz).2.
Qed.

(** Source for [federer_4_3_15_axial_slices]: the section
    at zero in Federer 4.3.15, p. 455. Translation carries
    a good locally rectifiable slice to height zero, and this
    one actual slice generates all other axial slices. *)
Theorem federer_4_3_15_axial_slices (T : C m) (hT : LFlat m T) :
  LRect m T -> @is_oriented_current_cylinder R h2 n m u T ->
  let Q := Sh T hT (E 0) in
  LRect k Q /\ At T hT (E 0) Q /\
  spt k Q `<=` [set x : X n | f x = 0] /\
  forall t, At T hT (E t) (tau k t Q).
Proof.
move=> hRect hC Q.
have hGood := current_cylinder_locally_rectifiable_slices_almost hT hRect.
have hPos := @euclidean_closed_ball_positive R 1 0 1 ltr01.
have [y [_ [hy hR]]] := @positive_measure_almost_point R (X 1) Leb hLeb _ _ hPos hGood.
pose s := tcoord y.
pose Z := Sh T hT y.
have hEy : E s = y := @euclidean_one_projectK R y.
have hAt : At T hT (E s) Z := @eq_ind_r (X 1) y (fun w => At T hT w Z) hy (E s) hEy.
have hZero : At T hT (E 0) (tau k (-s) Z) :=
  @eq_ind R (s + (-s)) (fun w => At T hT (E w) (tau k (-s) Z))
    (@current_cylinder_slice_translate T hT hC s (-s) Z hAt) 0 (addrN s).
have hAtQ : At T hT (E 0) Q.
  have hExists : exists W, At T hT (E 0) W by exists (tau k (-s) Z).
  exact: (xgetPex 0 hExists).
have hEq : tau k (-s) Z = Q := @map_slice_local_at_unique R h2 n 1 k (U n) (hU n)
  F hHeight T hT (E 0) (tau k (-s) Z) Q hZero hAtQ.
split.
- exact: (@eq_ind (C k) (tau k (-s) Z) (LRect k)
    (@current_cylinder_translation_locally_rectifiable R n u h2 k (-s) Z hR) Q hEq).
split; first exact hAtQ.
split.
- move=> x hx.
  have [he _] := @slice_local_fibre_support R h2 n 1 k F hHeight
    T hT (E 0) Q hAtQ x hx.
  have h := congr1 tcoord he.
  change (tcoord (E (f x)) = tcoord (E 0)) in h.
  by rewrite !euclidean_one_embedK in h.
move=> t.
exact: (@eq_ind R (0+t) (fun w => At T hT (E w) (tau k t Q))
  (@current_cylinder_slice_translate T hT hC 0 t Q hAtQ) t (add0r t)).
Qed.
End CurrentCylinderSlices.
