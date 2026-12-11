(** Federer (1969), 4.1.31, p. 391:
    a Lebesgue-null complement inside
    an actual open W makes
    the original restricted Euclidean boundary
    vanish there. Use the
    preceding local integral agreement and
    boundary E=0 from 4.1.7,
    p. 357. No normality
    or total mass hypothesis occurs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentTestExteriorDerivative CurrentSupportGeometry CurrentSupportAgreement
  EuclideanCharacteristicCurrent EuclideanFundamentalCurrent
  EuclideanCharacteristicLocalNullAgreement EuclideanLebesgueDimensions
  MeasureUP MeasureBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_characteristic_boundary_null_complement]:
    the reason both sides of
    the flattened boundary cannot lie
    in A in 4.1.31,
    p. 391. A
    full-dimensional current with only
    a null complement near W
    agrees there with the original
    Euclidean current, whose boundary is zero. *)
Theorem euclidean_characteristic_boundary_null_complement
    (R : realType) (h2 : (1+1:R)!=0) j
    (A W : set (R_n R j.+1))
    (hA : measure_measurable (@euclidean_lebesgue_measure R j.+1) A) :
  @open (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) W ->
  @euclidean_lebesgue_measure R j.+1 (W `\` A)=0%E ->
  @current_support R h2 j.+1 (fun _=>True)
    (fun x (_ : True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R j.+1)) x) j
    (@current_boundary R h2 j.+1 j (fun _=>True)
      (fun x (_ : True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R j.+1)) x)
      (@euclidean_characteristic_current R h2 j.+1 A hA)) `<=` (~` W).
Proof.
move=> hW hNull.
pose X := R_n R j.+1.
pose NX := inner_norm (@euclidean_inner_productP R j.+1).
pose Full := (fun _ : X=>True).
pose hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
pose E := @euclidean_fundamental_current R h2 j.+1.
pose T := @euclidean_characteristic_current R h2 j.+1 A hA.
pose hWhole := measure_measurable_whole (euclidean_lebesgue_is_measure R j.+1).
have hSets x : W x->~(W `\` A) x->(A x<->Full x).
  move=> hX hNot; split; first by [].
  move=> _; apply: contrapT=> hNotA; exact: hNot (conj hX hNotA).
have hAgreement (phi : @current_test_space R h2 j.+1 Full hFull j.+1) :
    @current_test_support R h2 j.+1 j.+1 Full hFull phi `<=` W ->
    @current_value R h2 j.+1 Full hFull j.+1 T phi=
      @current_value R h2 j.+1 Full hFull j.+1 E phi.
  move=> hPhi.
  have h := @euclidean_characteristic_current_local_null_agreement R h2 j.+1
    A Full W (W `\` A) hA hWhole hNull hSets phi hPhi.
  by rewrite euclidean_characteristic_current_whole in h.
have hBoundaryAgreement (phi : @current_test_space R h2 j.+1 Full hFull j) :
    @current_test_support R h2 j.+1 j Full hFull phi `<=` W ->
    @current_value R h2 j.+1 Full hFull j
      (@current_boundary R h2 j.+1 j Full hFull T) phi=
      @current_value R h2 j.+1 Full hFull j 0 phi.
  move=> hPhi.
  have hDerivative := @current_test_exterior_support_subset R h2 j.+1 j Full hFull phi.
  rewrite current_boundary_evaluation (hAgreement _ (fun x hx=>@hPhi x (@hDerivative x hx))).
  rewrite -current_boundary_evaluation euclidean_fundamental_current_boundary_zero.
  reflexivity.
have hOutside := @current_support_difference_agreement R h2 j.+1 j Full hFull
  (@current_boundary R h2 j.+1 j Full hFull T) 0 W hW hBoundaryAgreement.
rewrite subr0 in hOutside.
move=> x hx; exact: (@hOutside x hx).2.
Qed.
