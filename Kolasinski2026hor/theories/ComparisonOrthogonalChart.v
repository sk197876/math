(** Kolasiński, Lemma 10.13(2). Use the orthogonal graph charts
    of Federer 3.1.19(5), shrink to a Lipschitz base ball, and
    extend the graph map by Federer 2.10.43. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerProductUP InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness OrthogonalMaps OrthonormalFamilies
  AdjointUP Adjoint AdjointLaws AdjointCriteria FiniteCoordinates EuclideanSubmanifoldUP SubmanifoldChartsUP SubmanifoldEquivalences
  NormDifferentialUP NormClassOneUP NormRegularity NormClassOneLocalLipschitz
  CoveringFamilyUP MetricClosedBalls LipschitzUP LipschitzBasic LipschitzConstant NormMetricScaleContinuity KirszbraunTheorem.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardJacobians.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections DecayComparisonFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonOrthogonalChart.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation B d := (@euclidean_inner_product R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation GA := (projection_grassmann R n m).

Lemma mk2_10_13_chart_adjoint_projection_pair (p : {linear E n -> E m}) (j : {linear E m -> E n}) :
  is_orthogonal_map (B m) (B n) j -> is_adjoint (B m) (B n) j p ->
  exists (T : GA) (q : Hom (E n) (E l)), mk2_8_2_projections T (hom_of_linear p) q.
Proof.
move=> orth_j adj.
pose u i := j (@coordinate_basis R m i).
have orth_u : orthonormal_family (B n) u.
  move=> a b; rewrite /u orth_j; exact: (@coordinate_basis_orthonormal R m a b).
pose S := frame_projector (IP n) u.
have is_S : is_orthogonal_projector (IP n) (@coordinate_basisP R n) m S.
  by apply/(orthogonal_projector_frame (IP n) (@coordinate_basisP R n) m S); exists u.
pose T := projection_grassmann_of is_S.
have adjoint_value z : inner_adjoint (IP m) (IP n) (@coordinate_basisP R m) j z = p z.
  apply: (@inner_vectors_ext R (E m) _ (IP m))=> x.
  by rewrite (inner_adjointP (IP m) (IP n) (@coordinate_basisP R m) j) adj.
have S_E z : (set_val T : Hom (E n) (E n)) z = j (p z).
  rewrite projection_grassmann_ofE /S (@frame_projector_factor R n m u j (fun _ => erefl) z).
  by rewrite adjoint_value.
have section_p : cancel j p := (orthogonal_iff_adjoint_left_inverse (IP m) adj).1 orth_j.
have [p' [q [j' [i [_ normal _ kernel]]]]] := @mk2_adapted_projection_pair_exists R m l T.
exists T, q, (hom_of_linear j), i; split=> //.
move=> z; rewrite S_E; split.
- move=> fixed; exists (p z); first exact I.
  exact fixed.
move=> [x _ value]; change (j x = z) in value.
by rewrite -value section_p.
Qed.

Variables (M : set (X n)) (b : X n).
Local Notation graph p q g D := ((fun x : X m =>
  (euclidean_rectangular_adjoint p x+euclidean_rectangular_adjoint q (g x) : X n)) @` D).

Theorem mk2_10_13_lipschitz_graph_chart :
  (0 < m)%N -> @is_euclidean_submanifold R n m 1 M -> M b ->
  exists (O : set (X n)) (x0 : X m) (r : R) (T : GA)
    (p : Hom (E n) (E m)) (q : Hom (E n) (E l)) (g : X m -> X l) (L : R),
    let D := @metric_open_ball R (X m) x0 r in
    open O /\ O b /\ 0 < r /\ mk2_8_2_projections T p q /\
    is_metric_lipschitz_bound setT g L /\ M `&` O `<=` graph p q g D /\ graph p q g D `<=` M.
Proof.
move=> m0 submanifold Mb.
have [_ [_ [_ charts]]] := @federer_3_1_19 R n m 1 M m0 (leqnn 1).
have [W [p0 [j0 [psi [near [orth_j [adj [_ [_ [_ [smooth [in_M [section_p [reconstruct _]]]]]]]]]]]]]] :=
  (charts.1 submanifold) b Mb.
have [T [q frame]] := @mk2_10_13_chart_adjoint_projection_pair p0 j0 orth_j adj.
pose p := hom_of_linear p0.
have [_ [_ [_ [decomposition _]]]] := mk2_9_2_comparison_frame frame.
have Wb := @norm_domain_interior_member R (E n) (N n) (hN n) W b near.
have centre_in : (p0 @` W) (p0 b) by exists b.
have regular := (@norm_class_firstP R (E m) (E n) (N m) (N n) (hN m) (hN n) (p0 @` W) psi).1 smooth.
have [L [r [L0 [r0 [within lip_psi]]]]] := @norm_class_one_local_lipschitz R (E m) (E n)
  (N m) (N n) (hN m) (hN n) (p0 @` W) psi (p0 b) centre_in regular.
pose D := @metric_open_ball R (X m) (p b) r.
have in_D x : D x <-> N m (x-p0 b) < r.
  by rewrite /D /p /metric_open_ball /mkset inner_metric_distanceE hom_of_linearE -(opprB x (p0 b)) inner_normN.
have lip_local : is_metric_lipschitz_bound D (fun x : X m => (q (psi x) : X l)) L.
  split; first exact: ltW L0.
  move=> x y xd yd; rewrite !inner_metric_distanceE -(linB (hom_linear q)).
  have contracted := menne_projection_contract (mk2_8_2_projections_menne frame) (psi x-psi y).
  exact: le_trans contracted.2 (lip_psi x y ((in_D x).1 xd) ((in_D y).1 yd)).
have [g [lip_g [equal bound]]] := @federer_2_10_43 R m l D (fun x => q (psi x)) (metric_lipschitz_of_bound lip_local).
have lip_whole := least_metric_lipschitz_bound (metric_lipschitz_constant_specification lip_g).
pose w x := (euclidean_rectangular_adjoint p x+euclidean_rectangular_adjoint q (g x) : X n).
have graph_value x : D x -> w x = psi x.
  move=> xd; have pW := within x ((in_D x).1 xd).
  rewrite /w (equal x xd).
  have split := decomposition (psi x).
  by rewrite hom_of_linearE (section_p x pW) in split; exact: esym split.
have [a [a0 W_ball]] := near.
pose O := (@metric_open_ball R (X n) b a `&` (fun z : X n => (p z : X m)) @^-1` D).
have continuous_p : continuous (fun z : X n => (p z : X m)).
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X m) _ 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (menne_projection_contract (mk2_8_2_projections_menne frame) (x-y)).1.
have open_O : open O.
  apply: openI; first exact: metric_open_ball_open.
  exact: (@open_comp (X n) (X m) (fun z => p z) D (fun z _ => continuous_p z)
    (@metric_open_ball_open R (X m) (p b) r)).
exists O, (p b), r, T, p, q, g, (metric_lipschitz_constant lip_g); split; first exact open_O.
split.
- split.
  + change (is_true (mdist b b < a)); by rewrite mdistxx.
  change (is_true (mdist (p b : X m) (p b : X m) < r)); by rewrite mdistxx.
split; first exact r0.
split; first exact frame.
split; first exact lip_whole.
split.
- move=> z [Mz [Bz Dz]].
  have Wz : W z.
    have bound_z : N n (z-b) < a.
      by move: Bz; rewrite /metric_open_ball /mkset inner_metric_distanceE -(opprB z b) inner_normN.
    by have h := W_ball (z-b) bound_z; rewrite addrC subrK in h.
  exists (p z); first exact Dz.
  change (w (p z) = z).
  by rewrite graph_value // hom_of_linearE (reconstruct z (conj Mz Wz)).
move=> z [x Dx <-]; change (M (w x)); rewrite graph_value //.
exact: (in_M x (within x ((in_D x).1 Dx))).1.
Qed.

End ComparisonOrthogonalChart.
