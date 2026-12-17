(** Federer (1969), 4.3.11, p. 449: the coordinate slice at the
    specified level restricts to the open chart. Apply the limit
    of 4.3.1, p. 437, to the test extended by zero as in 4.1.7,
    pp. 357–359. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentPointEvaluation CurrentOpenRestriction FlatCurrentsUP
  LipschitzUP LipschitzBasic EuclideanLebesgueDimensions MapSliceBallForm MapSliceDefinition
  CurrentApproximationOpenRestriction
  MapSliceLimitExtension SlicePropertiesOpenContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenSlice.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Variables (U W : set X).
Hypotheses (hU : forall x, U x -> norm_domain_interior (NX N) U x)
  (hW : forall x, W x -> norm_domain_interior (NX N) W x)
  (hWU : forall x, W x -> U x).
Variable f : X->Y.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Local Notation hfW := (@metric_local_lipschitz_domain_restriction R (XT N) (XT n) U W f hWU hf).
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation CW a := (@current_space R h2 N W hW a).
Local Notation Res a := (@current_open_restriction R h2 N a W U hW hU hWU).
Local Notation Ext := (@current_open_test_extension R h2 N k W U hW hU hWU).
Variable T : C m.
Hypotheses (hTF : @is_flat_current R h2 N m U hU T)
  (hTR : @is_flat_current R h2 N m W hW (Res m T))
  (hSupport : @current_support R h2 N U hU m T `<=` W).

(** Source for [slice_transverse_open_slice]: the exact weak-limit
    restriction used for compact coordinate patches in Federer
    4.3.11, p. 449. This applies at any level where the original
    fixed-level limit in 4.3.1, p. 437, exists. *)
Theorem slice_transverse_open_slice (z : Y) (S : C k) :
  @is_map_slice_at R h2 N n k U hU f hf T hTF z S ->
  @is_map_slice_at R h2 N n k W hW f hfW (Res m T) hTR z (Res k S).
Proof.
move=> hAt psi.
pose Q := @map_slice_ball_quotient R h2 N n k U hU f hf T hTF z.
pose QW := @map_slice_ball_quotient R h2 N n k W hW f hfW (Res m T) hTR z.
have eQ r : QW r=Res k (Q r).
  rewrite /QW /Q /map_slice_ball_quotient linearZ.
  by rewrite (@slice_open_form_contraction R h2 N n k U W hU hW hWU f hf T hTF hTR
    (@map_slice_ball_form R h2 n z r) (map_slice_ball_form_baire h2 z r) hSupport).
have eV : (fun r=>@current_value R h2 N W hW k (QW r) psi)=
    (fun r=>@current_value R h2 N U hU k (Q r) (Ext psi)).
  by apply: funext=> r; rewrite eQ current_open_restriction_evaluation.
change (map_slice_radial_limit (fun r=>@current_value R h2 N W hW k (QW r) psi)
  (@current_value R h2 N W hW k (Res k S) psi)).
rewrite eV current_open_restriction_evaluation.
exact: (hAt (Ext psi)).
Qed.
End OpenSlice.
