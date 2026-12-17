(** Federer (1969), 4.3.15, p. 455. The addition map and
    the transverse projection are proper on the original strips. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormClassZeroTopology
  NormClassZeroWhole NormCompactFunctionBound NormBoundedLinearTopology
  NormFiniteLinearBound InnerNorm InnerNormedTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates FiniteNormMetricCompactness EuclideanOneCoordinate
  EuclideanBlockLinearMaps EuclideanCartesianMap EuclideanBoundedCartesianProduct EuclideanBallVolume
  CurrentSpaces CurrentCartesianDomain CurrentProperSupport
  CurrentProperOnContainingSet CurrentProperContainingCriterion
  SmoothCompactSet ProperMapUP CurrentTranslationHomotopy CurrentHomotopyUP
  SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackSealed SmoothPullbackCutoffTests
  CurrentCylinderMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderProper.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation Z := (X n.+1).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n)
  (hU 1) (hU n)).
Local Notation p := (@euclidean_first_block_map R 1 n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Variable u : X n.
Hypothesis hu : N n u = 1.
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation g := (@current_cylinder_projection R n u).
Local Notation H := (@current_translation_homotopy R n u).
Local Notation Strip b := ([set x : M n | `|f x| <= b]).
Local Notation Carrier b := (q @^-1` Strip b).
Local Notation hCarrier b := (fun (z : Z) (_ : Carrier b z) => conj Logic.I Logic.I).
Local Notation hHImage := (fun (z : Z) (_ : AB z) => Logic.I).
Local Notation hHClass := (@current_translation_homotopy_laws R n u).2.

Local Lemma cylinder_compact_norm_bound (K : smooth_compact_set (hN n) (U n)) :
  exists a : R, forall x, smooth_compact_carrier K x -> N n x <= a.
Proof.
have hId : continuous (fun x : M n => x) by move=> x; exact: cvg_id.
have [a [_ hBound]] := @norm_class_zero_compact_bounded R (X n) (X n)
  (N n) (N n) (hN n) (hN n) setT (smooth_compact_carrier K)
  (fun x => x) (smooth_compact_is_compact K) (fun _ _ => Logic.I)
  (norm_continuous_whole_class_zero hId).
by exists a.
Qed.

Local Lemma cylinder_strip_closed b : @closed (M n) (Strip b).
Proof.
pose B : set (M 1) := [set x | N 1 x <= b].
have hB : @compact (M 1) B :=
  @finite_norm_metric_ball_compact R (X 1) (N 1) (hN 1) 1
    (@coordinate_basis R 1) (@coordinate_basisP R 1) b.
have hClosed := compact_closed (@metric_hausdorff R (M 1)) hB.
have hF : continuous (F : M n -> M 1).
  apply: norm_bounded_linear_continuous.
  exact: (norm_finite_linear_bounded (hN n) (hN 1) (@coordinate_basisP R n) F).
have hEq : Strip b = (F @^-1` B).
  apply/seteqP; split=> x hx;
    have he : N 1 (F x) = `|f x|
      by change (N 1 (@euclidean_one_embed R (f x)) = `|f x|);
        rewrite -inner_norm_topologyE euclidean_norm_one /euclidean_one_embed ffunE.
  - change (is_true (N 1 (F x) <= b)); by rewrite he.
  change (is_true (N 1 (F x) <= b)) in hx.
  by rewrite he in hx.
rewrite hEq.
exact: (@continuous_closedP (M n) (M 1) F).1 hF B hClosed.
Qed.

Local Lemma cylinder_containing_proper d (A : set (X d)) (W : set (M d))
    (hWA : W `<=` A) (L : X d -> X n) :
  @closed (M d) W -> continuous (L : M d -> M n) ->
  (forall K : smooth_compact_set (hN n) (U n), exists a : R, forall z,
    W z -> smooth_compact_carrier K (L z) -> N d z <= a) ->
  is_proper_map (@current_map_on_containing_set R d n
    A (U n) W hWA L (fun _ _ => Logic.I)).
Proof.
move=> hW hL hBound.
apply: ((@current_containing_proper_compact_loci R d n A (U n) W hWA L
  (fun _ _ => Logic.I)).2)=> K.
have [a hA] := hBound K.
have hKC := compact_closed (@metric_hausdorff R (M n)) (smooth_compact_is_compact K).
have hPre := (@continuous_closedP (M d) (M n) L).1 hL _ hKC.
pose B : set (M d) := [set x | N d x <= a].
have hB : @compact (M d) B :=
  @finite_norm_metric_ball_compact R (X d) (N d) (hN d) d
    (@coordinate_basis R d) (@coordinate_basisP R d) a.
change (@compact (M d) (W `&` (L @^-1` smooth_compact_carrier K))).
apply: (@subclosed_compact (M d) _ B (closedI hW hPre) hB).
by move=> z [hz hK]; exact: hA z hz hK.
Qed.

(** The inverse images of compact sets in Federer 4.3.15,
    p. 455, are compact on the entire carrier of bounded height. *)
Local Lemma cylinder_addition_strip_proper b :
  is_proper_map (@current_map_on_containing_set R n.+1 n AB (U n)
    (Carrier b) (hCarrier b) H hHImage).
Proof.
have hQ : continuous (q : M n.+1 -> M n).
  apply: norm_bounded_linear_continuous.
  exact: (norm_finite_linear_bounded (hN n.+1) (hN n) (@coordinate_basisP R n.+1) q).
apply: (@cylinder_containing_proper n.+1 AB (Carrier b) (hCarrier b) H).
- change (@closed (M n.+1) ((q : M n.+1 -> M n) @^-1` Strip b)).
  exact ((@continuous_closedP (M n.+1) (M n) q).1 hQ (Strip b)
    (@cylinder_strip_closed b)).
- move=> z; exact: (@norm_class_zero_continuous_at R Z (X n)
    (N n.+1) (N n) (hN n.+1) (hN n) (U n.+1) H z
    (norm_class_continuous (@current_translation_homotopy_smooth_whole R n u 0)) Logic.I).
move=> K; have [a hA] := cylinder_compact_norm_bound K.
exists ((a+b)+(a+(a+b)))=> z hz hK.
have hBand : `|f (q z)| <= b := hz.
have hIm : N n (H z) <= a := hA (H z) hK.
rewrite (@current_cylinder_addition_coordinates R n u z) in hIm.
have [ht hx] := @current_cylinder_addition_bounds R n u hu
  (@euclidean_one_project R (p z)) (q z) a b hIm hBand.
apply: (le_trans (@euclidean_block_norm_triangle R 1 n z)).
rewrite -inner_norm_topologyE euclidean_norm_one.
exact: lerD ht hx.
Qed.

(** Source for [current_cylinder_addition_proper]: the image in
    Federer 4.3.15, p. 455, is proper when the source current is
    carried by a strip of bounded axial height. This is the
    proper-on-support hypothesis of 4.1.7, p. 359. *)
Lemma current_cylinder_addition_proper d b
    (P : @current_space R h2 n.+1 AB hAB d) :
  (forall z, @current_support R h2 n.+1 AB hAB d P z -> `|f (q z)| <= b) ->
  @is_current_proper_on_support R h2 n.+1 n d AB hAB (U n) P H hHImage.
Proof.
move=> hP.
exact: (@current_proper_on_containing_set R n.+1 n AB (U n) (Carrier b)
  (hCarrier b) H hHImage h2 d hAB P hP (@cylinder_addition_strip_proper b)).
Qed.

(** Source for [current_cylinder_addition_strip_test]: the
    compact pullback replacement of 4.1.7, p. 359, can be
    shared by the product current and every fixed-parameter
    product in the first assertion of 4.3.15, p. 455. *)
Lemma current_cylinder_addition_strip_test d b
    (phi : @current_test_space R h2 n (U n) (hU n) d) :
  exists (psi : @current_test_space R h2 n.+1 AB hAB d) (W : set (M n.+1)),
    open W /\ Carrier b `<=` W /\ W `<=` AB /\
      forall z, W z -> @current_test_value R h2 n.+1 AB hAB d psi z =
        @current_smooth_value R h2 n.+1 AB hAB d
          (@SmoothFormPullback.operator R h2 n.+1 n d AB (U n) hAB (hU n)
            H hHImage hHClass
            (smooth_test_inclusion (@current_smooth_space_laws R h2 n (U n) (hU n) d) phi)) z.
Proof.
pose hE := @current_smooth_space_laws R h2 n (U n) (hU n) d.
have [K hK] := smooth_test_support_bound hE phi.
have hL := @current_containing_proper_compact_preimage R n.+1 n AB (U n)
  (Carrier b) (hCarrier b) H hHImage (@cylinder_addition_strip_proper b) K.
pose L := @Build_smooth_compact_set R Z (N n.+1) (hN n.+1) AB
  [set z | Carrier b z /\ smooth_compact_carrier K (H z)]
  (fun z hz => hCarrier b z hz.1) hL.
have [Q [_ [W [hW [hCW [hWA hAgree]]]]]] :=
  @smooth_pullback_compact_locus_tests R h2 n.+1 n d AB (U n)
    hAB (hU n) (Carrier b) (hCarrier b) H hHImage hHClass K L
    (fun z hz hKz => conj hz hKz).
exists (Q (smooth_test_inclusion hE phi)), W; split=> //.
split=> //; split=> //.
exact: hAgree (smooth_test_inclusion hE phi) hK.
Qed.

(** Source for [current_cylinder_projection_proper]: g may
    push forward the cutoff current in Federer 4.3.15, p. 455.
    Its inverse images in a strip are bounded by the norm of
    its transverse image plus the strip radius. *)
Lemma current_cylinder_projection_proper d b
    (T : @current_space R h2 n (U n) (hU n) d) :
  (forall x, @current_support R h2 n (U n) (hU n) d T x -> `|f x| <= b) ->
  @is_current_proper_on_support R h2 n n d (U n) (hU n) (U n)
    T g (fun _ _ => Logic.I).
Proof.
move=> hT.
have hWU : Strip b `<=` U n by [].
apply: (@current_proper_on_containing_set R n n (U n) (U n) (Strip b) hWU g
  (fun _ _ => Logic.I) h2 d (hU n) T hT).
apply: (@cylinder_containing_proper n (U n) (Strip b) hWU g).
- exact: cylinder_strip_closed.
- move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X n)
    (N n) (N n) (hN n) (hN n) (U n) g x
    (norm_class_continuous (@current_cylinder_projection_smooth R n u 0)) Logic.I).
move=> K; have [a hA] := cylinder_compact_norm_bound K.
exists (b+a)=> x hx hK.
rewrite -{1}(@current_cylinder_projection_recompose R n u x)
  /current_cylinder_addition.
apply: (le_trans (real_seminorm_triangle (hN n).1 _ _)).
rewrite inner_normZ hu mulr1.
exact: lerD hx (hA (g x) hK).
Qed.
End CurrentCylinderProper.
