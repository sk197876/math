(** Federer (1969), 4.3.11, p. 449: inside the coordinate
    plateau the only boundary comes from the original current.
    Use the local scalar equality of 4.1.7, pp. 355–356,
    and the image and boundary laws of 4.1.14, p. 371. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  AlternatingForms AlternatingZero CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry
  CurrentBoundary CurrentBoundarySupport CurrentBoundaryOpenAgreement CurrentSupportLinearUnion
  CurrentContraction CurrentContractionSupport CurrentTestContractionSupport CurrentScalarPlateau
  FlatCurrentsUP CurrentLocallyFlatBoundary SmoothTestSpaces LipschitzUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j : nat.
Local Notation m := j.+1.
Local Notation E d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x : E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a q := (@current_space R h2 a (Full a) (hFull a) q).
Local Notation spt a q := (@current_support R h2 a (Full a) (hFull a) q).
Local Notation Flat a q := (@is_flat_current R h2 a q (Full a) (hFull a)).
Local Notation Dt q := (@current_test_space R h2 N (Full N) (hFull N) q).
Local Notation st q := (@current_test_support R h2 N q (Full N) (hFull N)).
Local Notation tv q := (@current_test_value R h2 N (Full N) (hFull N) q).
Local Notation ev q := (@current_value R h2 N (Full N) (hFull N) q).
Local Notation bd a := (@current_boundary R h2 a j (Full a) (hFull a)).
Local Notation inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 N (Full N) (hFull N) 0%N)).
Variable (Phi : E N->E m) (Psi : E m->E N).
Hypothesis hPhi : @is_locally_metric_lipschitz R (XT N) (XT m) (Full N) Phi.
Local Notation push q := (@CurrentFlatLipschitzPushforward.value R h2 N m q
  (Full N) (Full m) (hFull N) (hFull m) Phi (fun _ _=>Logic.I) hPhi).
Variables (T : C N m) (gamma : Dt 0%N).
Local Notation S := (@current_contraction R h2 N 0 m (Full N) (hFull N) (inc gamma) T).
Variable hS : Flat N m S.
Local Notation Q := (push m S hS).
Variable W : set (XT N).
Hypotheses (hW : open W) (hOne : forall x, W x -> tv 0%N gamma x=@zero_form R (E N) R^o 1)
  (hInverse : forall x, spt N m T x -> st 0%N gamma x -> Psi (Phi x)=x).

(** Source for [slice_transverse_cut_boundary]: the artificial
    cutoff boundary is absent on the chart plateau used in
    Federer 4.3.11, p. 449. *)
Lemma slice_transverse_cut_boundary :
  spt N j (bd N S) `&` W `<=` spt N j (bd N T).
Proof.
have hAgree (psi : Dt m) : st m psi `<=` W -> ev m S psi=ev m T psi.
  move=> hPsi; rewrite current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau R h2 N m (Full N) (hFull N) W
    (inc gamma) hOne psi hPsi).
have hDiff := @current_boundary_open_agreement R h2 N j (Full N) (hFull N) S T W hW hAgree.
move=> x [hx hxW].
have hSum : spt N j ((1:R)*:(bd N S-bd N T)+bd N T) x.
  by rewrite scale1r subrK.
have hUnion := @current_support_linear_union R h2 N j (Full N) (hFull N) 1 (bd N S-bd N T) (bd N T) x hSum.
by case: hUnion=> [hBad|hGood] //; exact: False_rect _ ((@hDiff x hBad).2 hxW).
Qed.

(** Source for [slice_transverse_chart_boundary]: the prescribed
    fibre of the coordinate boundary on the relevant plateau
    comes from the original boundary supports in Federer 4.3.11,
    p. 449. *)
Theorem slice_transverse_chart_boundary :
  spt m j (bd m Q) `&` (Psi @^-1` W) `<=` Phi @` (spt N j (bd N T) `&` W).
Proof.
move=> q [hq hWq].
pose hB := @flat_current_boundary R h2 N j (Full N) (hFull N) S hS.
have eB := @current_flat_lipschitz_pushforward_boundary R h2 N m j (Full N) (Full m)
  (hFull N) (hFull m) Phi (fun _ _=>Logic.I) hPhi S hS hB.
have hQSupport : spt m j (bd m Q) `<=` Phi @` spt N j (bd N S).
  rewrite eB; exact: (@current_flat_lipschitz_pushforward_support R h2 N m j (Full N) (Full m)
    (hFull N) (hFull m) Phi (fun _ _=>Logic.I) hPhi (bd N S) hB).
have [x hx e] := @hQSupport q hq.
have hxS := @current_boundary_support_subset R h2 N j (Full N) (hFull N) S x hx.
have hxT := @current_contraction_support_subset R h2 N 0 m (Full N) (hFull N) (inc gamma) T x hxS.
have hxG := @current_contraction_test_support_subset R h2 N 0 m (Full N) (hFull N) gamma T x hxS.
have hxW : W x by rewrite -(@hInverse x hxT hxG) e.
have hx0 := @slice_transverse_cut_boundary x (conj hx hxW).
exists x; [exact: (conj hx0 hxW)|exact: e].
Qed.
End ChartBoundary.
