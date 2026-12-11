(** Giusti (2003), Proposition 10.1 and Theorem 10.3. Changing
    the origin of an interior neighbourhood translates smooth
    compact tests and their actual differential fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom TensorUP
  NormDifferentialUP NormClassOneNormalization NormRegularity NormRegularityOperations
  CurrentMapDifferential MetricLipschitzCompactImage LipschitzUP EllipticSystemForms.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryTranslationClass.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variable U : set X.
Variable z : X.
Local Notation V := [set x : X | U (z+x)].
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.

Theorem giusti_10_1_translate_smooth_field (f : X -> Y) :
  norm_class_all_orders hNX hNY U f ->
  norm_class_all_orders hNX hNY V (fun x => f (z+x)).
Proof.
move=> hF j.
pose L := hom_of_linear (linear_id X).
have hL : norm_bounded_linear NX NX L.
  exists 1; split; first exact: ler01.
  by move=> x; change (NX x <= 1*NX x); rewrite mul1r.
have hC := @norm_class_constant R X X NX NX hNX hNX V z j hV.
have hI := @norm_class_linear R X X NX NX hNX hNX V L j hV hL.
have hAdd := @norm_class_add R X X NX NX hNX hNX V (fun _ => z) L j hC hI.
have hComp := @norm_class_composition R X X Y NX NX NY hNX hNX hNY V U
  (fun x => z+x) f j hAdd (hF j).
exact: (@norm_class_open_restriction R X Y NX NY hNX hNY _ V _ j
  (fun x hx => conj hx hx) hV hComp).
Qed.
End BoundaryTranslationClass.

Section BoundaryTranslationTest.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation d S f := (@current_map_differential R m k S f).
Variable U : set E.
Variable z : X.
Local Notation V := [set x : E | U (z+x)].
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.

Theorem giusti_10_1_translate_system_test (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  let phi x := theta (z+x) in
  is_elliptic_system_test V phi /\
  forall x, V x -> d V phi x = d U theta (z+x).
Proof.
move=> hTheta phi.
have hPhi : is_elliptic_system_test V phi.
  split.
  - exact: (@giusti_10_1_translate_smooth_field R X Y NX NY GX GY U z hV theta hTheta.1).
  have [K [hK [hKU hOff]]] := hTheta.2.
  pose inv x : E := -z+x.
  have hL : is_metric_lipschitz (K : set E) inv.
    exists 1; split; first exact: ltr01.
    split; first exact: ler01.
    move=> x y _ _; rewrite !inner_metric_distanceE mul1r /inv.
    by rewrite opprD opprK addrACA addNr add0r.
  have hC := @metric_lipschitz_compact_image R E E K inv hK hL.
  exists (inv @` K); split; first exact: hC.
  split.
  - by move=> x [y hy <-]; change (U (z+(-z+y))); rewrite addNKr; exact: hKU y hy.
  move=> x hx; apply: hOff=> hKx; apply: hx.
  by exists (z+x); [exact: hKx | rewrite /inv addKr].
split=> // x hx.
have hThetaD := @current_map_differential_actual R m k U theta hTheta.1 (z+x) hx.
have hT := @norm_differential_translate R X Y NX NY U theta z x 0 (d U theta (z+x)) hThetaD.
have ePhi : (fun y => theta (z+y)-0) = phi.
  by apply: funext=> y; rewrite /phi subr0.
rewrite ePhi in hT.
exact: (@current_map_differential_unique R m k V phi x _ hT).
Qed.
End BoundaryTranslationTest.
