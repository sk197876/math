(** Federer (1969), 4.1.31, pp.389–390:
    the precompact instance of the original
    coordinate chart 3.1.19(4), with the
    two auxiliary Lipschitz extensions used in
    the current argument. All maps are
    existential data; this record asserts no existence. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormCoordinateSystemUP LipschitzUP MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CompactChartSpecification.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation ST := (inner_metric_space (@euclidean_inner_productP R m)).
Variables U B : set X.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Local Notation A := (@metric_closed_ball R ST c r).
Local Notation V := ([set u : ST | @mdist R ST c u < r]).

(** Source for [is_submanifold_compact_coordinate_patch]:
    the original chart and compact shrink,
    plus literal agreement laws for auxiliary
    extensions. The ambient extension F need
    take values in U only on
    the actual compact source A.
    See Federer 4.1.31, pp. 389–390. *)
Record is_submanifold_compact_coordinate_patch : Prop := {
  (** Source for [compact_coordinate_radius_positive]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Choose a
      positive radius for the ball in the source coordinates of the
      smaller patch. *)
  compact_coordinate_radius_positive : 0<r;
  (** Source for [compact_coordinate_original_chart]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Use the
      coordinate system provided by 3.1.19(4) at the given point of the
      submanifold. *)
  compact_coordinate_original_chart : is_norm_coordinate_system hNX hNS B T0 V0 phi psi 1%N;
  (** Source for [compact_coordinate_target_open]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The smaller
      ambient chart neighbourhood T is open. *)
  compact_coordinate_target_open : @open IT T;
  (** Source for [compact_coordinate_base]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The chosen
      patch contains its centre b. *)
  compact_coordinate_base : T b;
  (** Source for [compact_coordinate_target_subset]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Shrink the
      original chart without leaving its target neighbourhood. *)
  compact_coordinate_target_subset : T `<=` T0;
  (** Source for [compact_coordinate_target_closure_compact]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Choose T
      with compact closure. *)
  compact_coordinate_target_closure_compact : @compact IT (@closure IT T);
  (** Source for [compact_coordinate_target_closure_inside]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Choose the
      closure of T inside U. *)
  compact_coordinate_target_closure_inside : @closure IT T `<=` U;
  (** Source for [compact_coordinate_source_open]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The
      auxiliary domain Z is open in the coordinate space. *)
  compact_coordinate_source_open : @open ST Z;
  (** Source for [compact_coordinate_source_compact_inside]:
      Federer 4.1.31, p. 389, first paragraph of the proof.
      The open set Z contains the closure of the source ball. *)
  compact_coordinate_source_compact_inside : A `<=` Z;
  (** Source for [compact_coordinate_source_subset]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Choose Z
      within the domain of the original inverse chart. *)
  compact_coordinate_source_subset : Z `<=` V0;
  (** Source for [compact_coordinate_inverse_lipschitz]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Restrict the
      inverse chart to the smaller Lipschitz neighbourhood in the source
      coordinates. *)
  compact_coordinate_inverse_lipschitz : @is_metric_lipschitz R ST IT Z psi;
  (** Source for [compact_coordinate_inverse_image]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The inverse
      chart takes its values in U on Z. *)
  compact_coordinate_inverse_image : forall u,Z u->U (psi u);
  (** Source for [compact_coordinate_patch_image]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The inverse
      chart maps the open source ball onto the part of the submanifold
      in T. *)
  compact_coordinate_patch_image : psi @` V=B `&` T;
  (** Source for [compact_coordinate_forward_image]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The forward
      coordinate map takes points of the smaller chart neighbourhood
      into the open source ball. *)
  compact_coordinate_forward_image : forall x,T x->V (phi x);
  (** Source for [compact_coordinate_forward_extension_lipschitz]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Use a
      Lipschitz extension of the forward coordinates. *)
  compact_coordinate_forward_extension_lipschitz : @is_metric_lipschitz R IT ST setT Phi;
  (** Source for [compact_coordinate_forward_extension_image]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The
      auxiliary forward map has range in Z. *)
  compact_coordinate_forward_extension_image : forall x,Z (Phi x);
  (** Source for [compact_coordinate_forward_extension_agreement]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The
      auxiliary map agrees with the forward coordinate map on T. *)
  compact_coordinate_forward_extension_agreement : forall x,T x->Phi x=phi x;
  (** Source for [compact_coordinate_inverse_extension_lipschitz]:
      Federer 4.1.31, p. 389, first paragraph of the proof. Use a
      Lipschitz extension of the inverse coordinates. *)
  compact_coordinate_inverse_extension_lipschitz : @is_metric_lipschitz R ST IT setT F;
  (** Source for [compact_coordinate_inverse_extension_agreement]:
      Federer 4.1.31, p. 389, first paragraph of the proof. The
      auxiliary map agrees with the inverse chart on the closed source
      ball. *)
  compact_coordinate_inverse_extension_agreement : forall u,A u->F u=psi u;
  (** Source for [compact_coordinate_inverse_extension_image]:
      Federer 4.1.31, p. 389, first paragraph of the proof. On that ball
      the auxiliary inverse takes its values in U, as required to push
      forward the restricted chart current. *)
  compact_coordinate_inverse_extension_image : forall u,A u->U (F u)
}.
End CompactChartSpecification.
