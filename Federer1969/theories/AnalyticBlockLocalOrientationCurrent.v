(** Federer (1969), 4.3.18, p. 459. The oriented analytic
    block in the blowup has closure inside its analytic domain.
    The local estimates of 4.2.28 suffice even when that closure
    is not compact. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FunctionalAnalyticManifold AnalyticSubmanifoldUP EuclideanSubmanifoldUP
  EuclideanSubmanifoldComponents IntegralCurrentLocalClasses
  AnalyticChainUP AnalyticChainOrientationField AnalyticChainBlockOrientation
  AnalyticChainBlockGerm AnalyticChainBlockCurrentGeometry
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  HausdorffMeasure InnerOwnNormTopology MeasureBasic CompactLocalFiniteMass
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldOrientationCurrentProperties
  SubmanifoldOrientationNormalized AnalyticSetLocalDepth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlockLocalOrientationCurrent.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := (j.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun z : R^o => `|z|).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Variables U S : set X.
Variable b : X.
Variables (f : 'I_(n-m) -> X -> R) (g : X -> R).
Hypothesis hP : @is_functional_analytic_presentation R n m U S f g.
Hypothesis hb : S b.
Hypothesis hUW : U `<=` W.
Local Notation B := (@connected_component XT S b).
Local Notation K := (@closure XT B).
Hypothesis hKU : K `<=` U.
Variable D : X -> 'I_(n-m) -> Hom X R^o.
Hypothesis hD : forall x, U x -> forall i,
  has_norm_differential NX NS U (f i) x (D x i).
Local Notation zeta := (@analytic_block_field R h2 n m hP.1 D B).
Local Notation C := (@current_space R h2 n W hW m).
Local Notation Spt d := (@current_support R h2 n W hW d).
Local Notation bd := (@current_boundary R h2 n j W hW).
Local Notation H := (@hausdorff_measure R XT m).

(** Source for [analytic_block_locally_finite_hausdorff]: the mass
    of the blowup block on compact sets in Federer 4.3.18, p. 459.
    Use the original local estimate on each point of its closure
    from 4.2.28, p. 433, and a finite cover of a compact set. *)
Lemma analytic_block_locally_finite_hausdorff (J : set XT) :
  compact J -> (H (B `&` J) < +oo)%E.
Proof.
move=> hJ; apply: (@compact_local_finite_mass R XT H B J
  (@hausdorff_measure_is_measure R XT m) hJ)=> x hx.
case: (pselect (K x))=> hxK.
- have [hI [_ _ _ _ [O [hO [hxO hF]]]]] :=
    @analytic_block_local_germ_data R n m U S b f g x hP hb (@hKU x hxK) hxK.
  exists O; split; first exact hO.
  split; first exact hxO.
  by rewrite inner_own_norm_hausdorff.
- exists (~` K); split; first exact: (@closed_openC XT K (@closed_closure XT B)).
  split; first exact: hxK.
  have -> : B `&` (~` K) = set0.
    apply/seteqP; split=> y; last by move=> [].
    by move=> [hy hNot]; exact: hNot (subset_closure hy).
  by rewrite measure_empty ?ltry //; exact: hausdorff_measure_is_measure.
Qed.

(** Source for [analytic_block_local_orientation_current]: the
    Hausdorff integration current with the block orientation
    of Federer 4.2.28, p. 433, including the block A in
    Federer 4.3.18, p. 459. *)
Theorem analytic_block_local_orientation_current :
  exists T : C,
    @is_submanifold_orientation_current R h2 n m W hW B zeta T /\
    @is_analytic_chain R h2 n W hW m T /\
    Spt m T `<=` K /\ Spt j (bd T) `<=` U `&` (K `\` B).
Proof.
have hSM := (@functional_analytic_presentation_exists R n m U S).2
  (ex_intro _ f (ex_intro _ g hP)).
have hB : @is_euclidean_submanifold R n m 1%N B :=
  @euclidean_submanifold_component R n m 1%N S b
    (analytic_submanifold_class_one (functional_analytic_submanifold_analytic hSM)).
have hField := @analytic_block_component_orienting R n m h2 U S b f g hP hP.1 D
  (ltn0Sn j) hD.
have hBU : B `<=` W := subset_trans (subset_closure (A:=B)) (subset_trans hKU hUW).
pose hFinite (J : set XT) (hJ : @compact XT J) (_ : J `<=` W) := @analytic_block_locally_finite_hausdorff J hJ.
pose T := @SubmanifoldOrientationCurrent.value R h2 n m W hW B zeta hBU hB hFinite hField.
have [hAction [hRect hOn]] := @submanifold_orientation_current_properties R h2 n j
  W hW B zeta hBU hB hFinite hField.
have hST : Spt m T `<=` K := @submanifold_orientation_current_closure_support R h2 n m
  W hW B zeta T hAction.
have hBd : Spt j (bd T) `<=` U `&` (K `\` B).
  move=> x hx; have hxK := @hST x (@current_boundary_support_subset R h2 n j W hW T x hx).
  exact: (conj (@hKU x hxK) (conj hxK (@hOn x hx).2)).
exists T; split=> //; split; last by split.
constructor.
- exact: locally_rectifiable_current_is_integral_flat hRect.
- move=> x hx; have hxK := @hST x hx.
  have hd := (@analytic_block_local_depths R n m U S b f g x hP hb (@hKU x hxK) hxK).1.
  exact: (leq_trans (@analytic_block_local_depth_mono R n _ _ x hST) hd).
- move=> x hx; have [hxU [hxK hxB]] := @hBd x hx.
  have hd := (@analytic_block_local_depths R n m U S b f g x hP hb hxU hxK).2 hxB.
  exact: (leq_trans (@analytic_block_local_depth_mono R n _ _ x hBd) hd).
Qed.
End AnalyticBlockLocalOrientationCurrent.
