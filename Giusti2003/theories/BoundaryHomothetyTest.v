(** Giusti (2003), section 10.2, p. 357. Under a homothety,
    a smooth vector test remains a smooth compactly supported
    test. Scale the output by the inverse factor so that its
    gradient is simply composed with the homothety. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP Hom TensorUP NormDifferentialUP NormDifferentialLinear
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormOpenDomainLaws NormClassOneUP NormRegularity NormRegularityOperations NormMetricScaleContinuity
  EllipticSystemForms EllipticTestExtension CurrentMapDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHomothetyTest.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation D f := (@current_map_differential R m k setT f).
Variable r : R.
Hypothesis hr : 0 < r.
Local Lemma giusti_10_7_inverse_radius_positive : 0 < r^-1.
Proof. by rewrite invr_gt0. Qed.
Local Notation hRi := giusti_10_7_inverse_radius_positive.
Local Notation T := (fun x : E => (r*:x : E)).
Local Notation S := (fun x : E => (r^-1*:x : E)).

Theorem giusti_10_7_dilation_test (W : set E) (theta : X -> Y) :
  (forall x, (T @^-1` W) x -> norm_domain_interior NX (T @^-1` W) x) ->
  is_elliptic_system_test W theta ->
  is_elliptic_system_test (T @^-1` W) (fun x => r^-1*:theta (T x)) /\
  forall x, D (fun y => r^-1*:theta (T y)) x = D theta (T x).
Proof.
move=> hW hTheta.
have hFull := (@elliptic_test_whole_extension R m k W theta hTheta).1.
pose L : Hom X X := r*:hom_of_linear (linear_id X).
have eL x : L x=T x by rewrite /L hom_scaleE hom_of_linearE.
have hL : norm_bounded_linear NX NX L.
  exists r; split; first exact: ltW hr.
  by move=> x; rewrite eL inner_normZ (ger0_norm (ltW hr)).
have hST : cancel T S by move=> x; rewrite scalerA mulVf ?gt_eqF // scale1r.
have hTS : cancel S T by move=> x; rewrite scalerA mulfV ?gt_eqF // scale1r.
pose phi x := r^-1*:theta (T x).
have hPhi j : norm_class GX GY setT phi j.
  have h := @norm_class_linear R X X NX NX GX GX setT L j
    (fun x _ => norm_full_domain_interior NX x) hL.
  apply: (@norm_class_scale R X Y NX NY GX GY setT (fun x => theta (T x))).
  have e : (fun x => theta (T x))=(fun x => theta (L x)) by apply: funext=> x; rewrite eL.
  rewrite e; exact: (norm_class_compose_on (fun _ _ => Logic.I) h (hFull j)).
split.
- split.
  + move=> j; exact: (@norm_class_open_restriction R X Y NX NY GX GY setT _ phi j
      (fun _ _ => Logic.I) hW (hPhi j)).
  have [C [hC [hCW hOff]]] := hTheta.2.
  have hSC : continuous S.
    apply: (@metric_fixed_lipschitz_continuous R E E S r^-1 ltac:(rewrite invr_ge0; exact: ltW hr))=> x y.
    by rewrite !inner_metric_distanceE -scalerBr inner_normZ (ger0_norm (ltW hRi)).
  exists (S @` C); split; first exact: (continuous_compact (continuous_subspaceT hSC) hC).
  split.
  + move=> y [x hx <-]; change (W (T (S x))).
    exact (eq_ind_r (fun y : E => W y) (@hCW x hx) (hTS x)).
  move=> x hx; rewrite /phi hOff ?scaler0 // => hTx.
  apply: hx; exists (T x)=> //.
move=> x.
have hx := norm_full_domain_interior NX x.
have hD := @norm_differential_linear R X X NX NX GX GX setT x L hx hL.
have hT := @current_map_differential_actual R m k setT theta hFull (L x) Logic.I.
have h := norm_differential_chain GX GX GY hD hT.
have h0 := @norm_differential_restrict R X Y NX NY _ setT _ x _
  (fun _ _ => conj Logic.I Logic.I) hx h.
have hScaled := norm_differential_scale GX GY r^-1 h0.
have ePhi : (fun z => r^-1*:theta (L z))=phi by apply: funext=> z; rewrite eL.
rewrite ePhi in hScaled.
have eD := @current_map_differential_unique R m k setT phi x _ hScaled.
change (D phi x=D theta (T x)).
rewrite eD; apply: hom_ext=> v.
by rewrite hom_scaleE hom_compE !eL linearZ scalerA mulVf ?gt_eqF // scale1r.
Qed.
End BoundaryHomothetyTest.
