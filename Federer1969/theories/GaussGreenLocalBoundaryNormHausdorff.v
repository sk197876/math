(** Federer (1969), 4.1.31, p. 391:
    express the actual signed face
    action in the same norm-metric
    Hausdorff presentation as the original
    submanifold orientation current. The earlier
    identity isometry equates both measures
    on every ambient subset. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentSpaces CurrentBoundary
  CurrentOpenRestriction CurrentOpenDensityActionUP EuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureRestriction HausdorffMeasure GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenMiddleFaceGeometry GaussGreenLocalCharacteristicBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_local_boundary_unit_sign_norm]:
    the original local r=+1 or
    -1 identity in 4.1.31,
    p. 391, with exactly the
    Hausdorff measure used by the
    preceding oriented-current interface. No
    measure-equivalence premise is added. *)
Theorem gauss_green_local_boundary_unit_sign_norm
    (R : realType) (h2 : (1+1:R)!=0) j
    (A B : set (R_n R j.+1))
    (hOpen : @open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A)
    (hBoundary : B=(@closure (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) A `\` A))
    (hPlane : B `&` (@gauss_green_unit_cube R j.+1)=@gauss_green_middle_face R j) :
  @current_support R h2 j.+1 (fun _=>True)
    (fun x (_:True)=>norm_full_domain_interior
      (inner_norm (@euclidean_inner_productP R j.+1)) x) j
    (@current_boundary R h2 j.+1 j (fun _=>True)
      (fun x (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R j.+1)) x)
      (@euclidean_characteristic_current R h2 j.+1 A
        (@euclidean_distribution_measure_open R j.+1 A hOpen))) 0 ->
  exists c : R,(c= 1 \/ c= -1) /\
    @is_open_current_density_action R h2 j.+1 j
      (@gauss_green_unit_cube R j.+1) (@gauss_green_unit_cube_interior R j.+1)
      (measure_restrict (@hausdorff_measure R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) j)
        (@gauss_green_middle_face R j))
      (fun _=>c*:@gauss_green_middle_face_vector R j)
      (@current_open_restriction R h2 j.+1 j (@gauss_green_unit_cube R j.+1)
        (fun _=>True) (@gauss_green_unit_cube_interior R j.+1)
        (fun x (_:True)=>norm_full_domain_interior
          (inner_norm (@euclidean_inner_productP R j.+1)) x) (fun _ _=>Logic.I)
        (@current_boundary R h2 j.+1 j (fun _=>True)
          (fun x (_:True)=>norm_full_domain_interior
            (inner_norm (@euclidean_inner_productP R j.+1)) x)
          (@euclidean_characteristic_current R h2 j.+1 A
            (@euclidean_distribution_measure_open R j.+1 A hOpen)))).
Proof.
move=> hSupport.
have hMeasure : @hausdorff_measure R (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R j.+1))) j=
    @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R j.+1)) j.
  apply: funext=> E; exact: inner_own_norm_hausdorff.
rewrite hMeasure.
exact: (@gauss_green_local_boundary_unit_sign R h2 j A B hOpen hBoundary hPlane hSupport).
Qed.
