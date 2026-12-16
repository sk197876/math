(** Kolasiński, Theorem 10.8. The local Hölder estimate on the
    top differential in Isakov's Whitney extension implies the
    compact Hölder estimates for the Hilbert length of
    Federer 1.10.6 and 5.2.15(7). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP Hom FiniteCoordinates EuclideanStiefelInnerSplitting LinearGroupTopology
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  NormRegularity NormHigherDifferentialUP NormHigherDifferentialUnique
  EllipticDifferentialHilbertInner RegularityStatement RegularityJetPartials
  HolderConstant HolderLocalCompact CoveringFamilyUP MetricClosedBalls RealPower.
From Isakov1987 Require Import HolderWhitneyExtension.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderJetNormBridge.
Variables (R : realType) (m l k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z i := (@ContinuousMultilinear.space R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev i := (@ContinuousMultilinear.evaluation R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN i := (@ContinuousMultilinear.norm R i (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ i := (ContinuousMultilinear.laws i (hN m) (hN l)).

Theorem mk2_10_8_holder_class_from_top_field (u : E m -> E l) (D : X m -> Z k) (alpha : R) :
  0 < alpha -> norm_class (hN m) (hN l) setT u k ->
  (forall x, has_norm_higher_differential (N m) (fun i => ev i) (fun i => ZN i) setT u k x (D x)) ->
  @isakov_2_holder_top_field R m (fun i => Z i) (fun i => ZN i) k D alpha ->
  @is_holder_jet_class R m (E l) (@euclidean_inner_product R l) (IP l) setT u k alpha.
Proof.
move=> alpha0 smooth actual local.
split; first exact smooth.
have [H [hH [H_length [M [M0 bounded]]]]] :=
  @elliptic_differential_hilbert_inner_exists R (E m) (E l) (Z k)
    (@euclidean_inner_product R m) (@euclidean_inner_product R l) (IP m) (IP l) m k
    (@coordinate_basis R m) (@coordinate_basisP R m) (@euclidean_coordinate_orthonormal_family R m)
    (ev k) (ZN k) (hZ k).
exists H,hH; split; first exact H_length.
pose J := @regularity_jet R m (E l) (@euclidean_inner_product R l) (IP l) setT u k.
have J_D x : J x=D x.
  exact: (norm_higher_differential_unique (hN m) (hN l) (fun i => hZ i)
    (regularity_jet_actual smooth (Logic.I : (setT : set (E m)) x)) (actual x)).
apply: (@holder_constant_compact_local R (X m) (inner_metric_space hH) setT J alpha alpha0).
move=> a _.
have [r [C [r0 [C0 bound]]]] := local a.
exists r; split; first exact r0.
suff hB : is_holder_bound (metric_open_ball a r) (J : X m -> inner_metric_space hH) alpha (M*C).
  exact: le_lt_trans (holder_constant_least_finite hB) (ltry _).
split; first exact: mulr_ge0 M0 C0.
move=> x y ax ay.
rewrite !inner_metric_distanceE !J_D.
have near z : metric_open_ball a r z -> N m (z-a) < r.
  by move=> hz; move: hz; rewrite /metric_open_ball /mkset /= metric_sym inner_metric_distanceE.
have cap := bounded (D x-D y).
rewrite hom_identityE in cap.
apply: le_trans cap _.
rewrite -mulrA.
exact: (@ler_wpM2l R M M0 _ _ (bound x y (near x ax) (near y ay))).
Qed.

End HolderJetNormBridge.
