(** Federer (1969), 4.3.15, p. 455. The cutoff current uses
    the original smooth contraction and is carried in a height strip. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormClassZeroWhole NormClassZeroTopology NormCompactFunctionBound
  InnerNorm InnerNormedTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBallVolume
  AlternatingForms AlternatingZero AlternatingDual AlternatingProduct ScalarCoefficients
  CurrentSpaces CurrentCoefficientNorms CurrentTestFormProduct CurrentContraction CurrentPointEvaluation
  CurrentTestValueLaws
  CurrentCylinderMaps CurrentCylinderAverage CurrentPushforwardDirac
  CurrentMapDifferential CurrentClassOneMapDifferential
  SmoothTestSpaces SmoothTestEvaluation SmoothCompactSet SmoothFunctionSupport SmoothFormPullbackUP
  SmoothFormPullbackSealed SmoothFormPullbackSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderCutoff.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation C := (@current_space R h2 n (U n) (hU n) j).
Local Notation DT d m := (@current_test_space R h2 d (U d) (hU d) m).
Local Notation hE d m := (@current_smooth_space_laws R h2 d (U d) (hU d) m).
Local Notation valD d m := (@current_test_value R h2 d (U d) (hU d) m).
Local Notation valE d m := (@current_smooth_value R h2 d (U d) (hU d) m).
Local Notation spt := (@current_support R h2 n (U n) (hU n) j).
Variable u : X n.
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation hF := (@current_cylinder_height_smooth R n u).
Local Notation hImage := (fun (x : X n) (_ : U n x) => Logic.I).
Variable psi : DT 1 0.
Local Notation c z := (zero_form_value (valD 1 0 psi z)).

(** Source for [current_cylinder_cutoff_form]: the original
    smooth scalar multiplier psi composed with f in Federer
    4.3.15, p. 455, as a form of degree zero. *)
Definition current_cylinder_cutoff_form :=
  @SmoothFormPullback.operator R h2 n 1 0 (U n) (U 1) (hU n) (hU 1) F hImage hF
    (smooth_test_inclusion (hE 1 0) psi).
Local Notation alpha := current_cylinder_cutoff_form.

(** Source for [current_cylinder_cutoff_form_value]: the
    multiplier in Federer 4.3.15, p. 455, uses the scalar
    pullback of 4.1.6, p. 354. *)
Lemma current_cylinder_cutoff_form_value x :
  zero_form_value (valE n 0 alpha x) = c (F x).
Proof.
pose L := @current_map_differential R n 1 (U n) F x.
have hL := @current_map_differential_actual R n 1 (U n) F hF x Logic.I.
rewrite /current_cylinder_cutoff_form
  (@smooth_form_pullback_values R n 1 0 (U n) (U 1) _ _
    (valE 1 0) (valE n 0) F _
    (@SmoothFormPullback.laws R h2 n 1 0 (U n) (U 1) (hU n) (hU 1) F hImage hF)
    (smooth_test_inclusion (hE 1 0) psi) x L Logic.I hL).
exact: current_pullback_zero_coefficient.
Qed.

(** Source for [current_cylinder_cutoff_current]: the original
    C restricted by psi composed with f in Federer 4.3.15,
    p. 455, is the smooth contraction of 4.1.7, pp. 355–356. *)
Definition current_cylinder_cutoff_current (T : C) :=
  @current_contraction R h2 n 0 j (U n) (hU n) alpha T.

(** Source for [current_cylinder_cutoff_bounded]: the cutoff
    in Federer 4.3.15, p. 455, restricts the height of the
    current's support to the compact support of psi. *)
Lemma current_cylinder_cutoff_bounded (T : C) :
  @current_cylinder_height_bounded R h2 n j u (current_cylinder_cutoff_current T).
Proof.
have [K hK] := smooth_test_support_bound (hE 1 0) psi.
pose A := smooth_compact_carrier K.
have hClosed : @closed (M 1) A :=
  compact_closed (@metric_hausdorff R (M 1)) (smooth_compact_is_compact K).
have hFCont : continuous (F : M n -> M 1).
  move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X 1)
    (N n) (N 1) (hN n) (hN 1) (U n) F x
    (norm_class_continuous (hF 0%N)) Logic.I).
pose W : set (M n) := F @^-1` (~` A).
have hW : @open (M n) W := (@continuousP (M n) (M 1) F).1 hFCont
  _ (closed_openC hClosed).
have hZero x : W x -> valE n 0 alpha x = 0.
  move=> hx; exact: (@smooth_form_pullback_zero_off_compact R h2 n 1 0
    (U n) (U 1) (hU n) (hU 1) F hImage hF
    (smooth_test_inclusion (hE 1 0) psi) K hK x Logic.I hx).
have hImageBound x : spt (current_cylinder_cutoff_current T) x -> A (F x).
  move=> [_ hSpt]; apply: contrapT=> hx.
  apply: hSpt; exists W; split; last exact: hx.
  split; first exact: hW.
  move=> phi hPhi.
  rewrite /current_cylinder_cutoff_current current_contraction_evaluation.
  have -> : @current_test_form_product R h2 n 0 j (U n) (hU n) alpha phi = 0.
    apply: (smooth_test_values_extensional (hE n j))=> y _.
    change (valD n j (@current_test_form_product R h2 n 0 j (U n) (hU n) alpha phi) y =
      valD n j (0 : DT n j) y).
    rewrite (@current_test_zero_value R h2 n j (U n) (hU n) y)
      (@current_test_form_product_values R h2 n 0 j (U n) (hU n) alpha phi y Logic.I).
    case: (pselect (W y))=> hy.
    - by rewrite (hZero y hy)
        (bil0l (@form_wedge_bilinear R h2 (X n) R^o _ (scalar_bilinear R) 0 j)).
    have hPhi0 : valD n j phi y = 0.
      apply: contrapT=> hNot; apply: hy; apply: hPhi.
      exact: (@smooth_function_nonzero_in_support R (X n) (A_m (X n) R^o j)
        (N n) (hN n) (U n) (DT n j) (valD n j) phi y Logic.I hNot).
    by rewrite hPhi0
      (bil0r (@form_wedge_bilinear R h2 (X n) R^o _ (scalar_bilinear R) 0 j)).
  by rewrite linear0.
have hId : continuous (fun x : M 1 => x) by move=> x; exact: cvg_id.
have [b [_ hBound]] := @norm_class_zero_compact_bounded R (X 1) (X 1)
  (N 1) (N 1) (hN 1) (hN 1) setT A (fun x => x)
  (smooth_compact_is_compact K) (fun _ _ => Logic.I)
  (norm_continuous_whole_class_zero hId).
exists b=> x hx.
have hB := hBound (F x) (hImageBound x hx).
rewrite -inner_norm_topologyE euclidean_norm_one in hB.
change (is_true (`|@euclidean_one_embed R (f x) ord0| <= b)) in hB.
by rewrite /euclidean_one_embed ffunE in hB.
Qed.
End CurrentCylinderCutoff.
