(** Federer (1969), 4.5.6, pp. 478–479. Around a compact ball,
    a locally normal current and its boundary agree with the
    compact smooth scalar truncation used to apply slicing. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentSupportAgreement NormalCurrentsUP SmoothCompactSet SmoothTestSpaces
  CurrentContraction CurrentScalarCutoffs CurrentScalarPlateau
  LocallyNormalScalarContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenLocalNormalCompactPlateau.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation C k := (@current_space R h2 n F hF k).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation hE k := (@current_smooth_space_laws R h2 n F hF k).
Local Notation Spt k := (@current_support R h2 n F hF k).

(** Source for [gauss_green_local_normal_compact_plateau]: the actual
    compact test contraction gives a normal current with the same
    germ on an open neighbourhood of K, as needed in the blow-up
    argument in 4.5.6, pp. 478–479. *)
Lemma gauss_green_local_normal_compact_plateau (K : smooth_compact_set hN F)
    (T : C j.+1) :
  @is_locally_normal_current R h2 n F hF j.+1 T ->
  exists (W : set XT) (S : C j.+1),
    [ /\ open W, smooth_compact_carrier K `<=` W,
      @is_normal_current R h2 n F hF j.+1 S,
      Spt j.+1 (T - S) `<=` ~` W & Spt j (Bd T - Bd S) `<=` ~` W ].
Proof.
move=> hT.
have [gamma [W [hW [hKW [_ hOne]]]]] := @current_compact_scalar_cutoff R h2 n F
  hF K.
pose phi := smooth_test_inclusion (hE 0%N) gamma.
pose S := @current_contraction R h2 n 0 j.+1 F hF phi T.
have hS := @locally_normal_compact_scalar_contraction R h2 n F hF j.+1 gamma T
  hT.
have hSame : Spt j.+1 (T - S) `<=` ~` W.
  have h := @current_support_difference_agreement R h2 n j.+1 F hF T S W hW.
  apply: (subset_trans (h _) (fun x hx=> hx.2)) => psi hPsi.
  rewrite /S current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau R h2 n j.+1 F hF W phi hOne psi
    hPsi).
exists W, S; constructor=> //.
rewrite -linearB.
exact: subset_trans (@current_boundary_support_subset R h2 n j F hF (T-S))
  hSame.
Qed.
End GaussGreenLocalNormalCompactPlateau.
