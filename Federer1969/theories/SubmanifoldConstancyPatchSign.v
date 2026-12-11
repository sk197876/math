(** Federer (1969), 4.1.31(2), p.390:
    replace a local signed real constant
    by its nonnegative magnitude, reversing
    the local orientation exactly when necessary.
    The original positive degree is retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentCoefficientNorms CurrentSpaces CurrentSupportGeometry
  SubmanifoldOrientationUP SubmanifoldOrientationBasic SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationActionScale SubmanifoldConstancyPatchUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_constancy_patch_nonnegative_exists]:
    the local p and orienting field
    in the printed nonnegative comparison.
    The same actual ambient neighbourhood and
    original tests are retained in both signs.
    See Federer 4.1.31(2), p. 390. *)
Theorem submanifold_constancy_patch_nonnegative_exists
    (R : realType) (h2 : (1+1:R)!=0) n j
    (U : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (T : @current_space R h2 n U hU j.+1)
    (b : R_n R n) (Q : set (R_n R n)) (c : R)
    (eta : set_type (Q : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n j.+1)) :
  Q b -> Q `<=` B ->
  @open (subspace (B : set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))))) Q ->
  @connected (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) Q ->
  @is_submanifold_orienting_field R h2 n j.+1 Q eta ->
  (exists W : set (R_n R n),
    @open (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) W /\
    W b /\ W `<=` U /\ B `&` W=Q /\
    exists P : @current_space R h2 n U hU j.+1,
      @is_submanifold_orientation_current R h2 n j.+1 U hU Q eta P /\
      forall phi : @current_test_space R h2 n U hU j.+1,
        @current_test_support R h2 n j.+1 U hU phi `<=` W ->
        @current_value R h2 n U hU j.+1 T phi=
          c*@current_value R h2 n U hU j.+1 P phi) ->
  exists p eta',@is_submanifold_constancy_patch R h2 n j U hU B T b Q p eta'.
Proof.
move=> hQb hQB hOpen hConnected hEta
  [W [hW [hWb [hWU [hBQ [P [hP hAgree]]]]]]].
case: (lerP 0 c)=> hSign.
- exists c,eta; constructor=>//.
  exists W; split; first exact: hW.
  split; first exact: hWb.
  split; first exact: hWU.
  split; first exact: hBQ.
  exists P; split; [exact: hP|exact: hAgree].
- pose eta' := fun q=> -eta q.
  have hOpposite := @submanifold_orienting_field_opposite R h2 n j.+1 Q eta
    (ltn0Sn j) hEta.
  have hAction := @submanifold_orientation_current_action_scale R h2 n j.+1
    U hU Q eta P (-1) hP.
  have hField : (fun q=>(-1:R)*:eta q)=eta'.
    apply: funext=> q; by rewrite scaleN1r.
  rewrite hField in hAction.
  exists (-c),eta'; constructor=>//.
  - by rewrite oppr_ge0; exact: ltW hSign.
  - exists W; split; first exact: hW.
    split; first exact: hWb.
    split; first exact: hWU.
    split; first exact: hBQ.
    exists ((-1:R)*:P); split; first exact: hAction.
    move=> phi hPhi.
    have hScale : @current_value R h2 n U hU j.+1 ((-1:R)*:P) phi=
        (-1)*@current_value R h2 n U hU j.+1 P phi.
      by rewrite (linZ (hom_linear (@current_value R h2 n U hU j.+1))) hom_scaleE.
    by rewrite (hAgree phi hPhi) hScale mulN1r mulrNN.
Qed.
