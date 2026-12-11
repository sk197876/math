(** Federer (1969), 4.1.31(2), p.389:
    remove the relatively closed extraneous
    support before choosing the original
    precompact coordinate patch. No closedness
    or local Hausdorff finiteness of the
    whole manifold in U is added. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormOpenTopology
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry EuclideanSubmanifoldUP
  CurrentExtraneousSupportDomain SubmanifoldCompactChartUP SubmanifoldCompactChartExistence
  NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_support_coordinate_patch_exists]:
    the original extra choice T intersect
    spt Gamma contained in B in
    the proof of 4.1.31(2). Every
    auxiliary image condition follows on the
    smaller open domain before inclusion in U.
    See Federer 4.1.31(2), p. 389. *)
Theorem submanifold_support_coordinate_patch_exists
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (hBU : B `<=` U) (hB : @is_euclidean_submanifold R n m 1%N B)
    (Gamma : @current_space R h2 n U hU m)
    (hExtraneous : @closed (subspace (U : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))))
      (@current_support R h2 n U hU m Gamma `\` B)) b (hb : B b) :
  exists T0 V0 phi psi T Z c r Phi F,
    @is_submanifold_compact_coordinate_patch R n m U B b
      T0 V0 phi psi T Z c r Phi F /\
    forall x,T x -> @current_support R h2 n U hU m Gamma x -> B x.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose O := U `\` (@current_support R h2 n U hU m Gamma `\` B).
have hO : @open XT O := @current_extraneous_support_open_domain R h2 n m
  U hU B Gamma hExtraneous.
have hOi : forall x,O x->norm_domain_interior NX O x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX O x).2.
  exact: open_nbhs_nbhs (conj hO hx).
have hBO : B `<=` O.
  move=> x hx; split; first exact: @hBU x hx.
  by move=> [_ hNot]; exact: hNot hx.
have [T0 [V0 [phi [psi [T [Z [c [r [Phi [F hPatch]]]]]]]]]] :=
  @submanifold_compact_coordinate_patch_exists R n m O hOi B hBO hB b hb.
have hOU : O `<=` U by move=> x hx; exact: hx.1.
have hPatchU : @is_submanifold_compact_coordinate_patch R n m U B b
    T0 V0 phi psi T Z c r Phi F.
  constructor.
  - exact: compact_coordinate_radius_positive hPatch.
  - exact: compact_coordinate_original_chart hPatch.
  - exact: compact_coordinate_target_open hPatch.
  - exact: compact_coordinate_base hPatch.
  - exact: compact_coordinate_target_subset hPatch.
  - exact: compact_coordinate_target_closure_compact hPatch.
  - exact: subset_trans (compact_coordinate_target_closure_inside hPatch) hOU.
  - exact: compact_coordinate_source_open hPatch.
  - exact: compact_coordinate_source_compact_inside hPatch.
  - exact: compact_coordinate_source_subset hPatch.
  - exact: compact_coordinate_inverse_lipschitz hPatch.
  - move=> u hu; exact: @hOU (psi u) (compact_coordinate_inverse_image hPatch hu).
  - exact: compact_coordinate_patch_image hPatch.
  - exact: compact_coordinate_forward_image hPatch.
  - exact: compact_coordinate_forward_extension_lipschitz hPatch.
  - exact: compact_coordinate_forward_extension_image hPatch.
  - exact: compact_coordinate_forward_extension_agreement hPatch.
  - exact: compact_coordinate_inverse_extension_lipschitz hPatch.
  - exact: compact_coordinate_inverse_extension_agreement hPatch.
  - move=> u hu; exact: @hOU (F u) (compact_coordinate_inverse_extension_image hPatch hu).
exists T0,V0,phi,psi,T,Z,c,r,Phi,F; split; first exact: hPatchU.
move=> x hx hSupport.
have hTO : T `<=` O := subset_trans
  (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) T)
  (compact_coordinate_target_closure_inside hPatch).
have hOx : O x := @hTO x hx.
apply: contrapT=> hNot; exact: hOx.2 (conj hSupport hNot).
Qed.
