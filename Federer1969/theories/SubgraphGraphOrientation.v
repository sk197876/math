(** Federer (1969), 4.5.9, proof of (1), p. 486: the n-vector field
    x |-> <e_1 ^ ... ^ e_n, wedge_n Dg(x)> = D_1 g(x) ^ ... ^ D_n g(x)
    of the integrand of g_# E^n (4.1.25, p. 383), defined wherever Df(x)
    exists (and 0 elsewhere), and its mass J_n g(x) =
    (1 + sum_i [D_i f(x)]^2)^(1/2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerNorm HilbertFormCompactness NormDifferentialUP
  NormDifferentialDirectional GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanBlockLinearMaps ExteriorGrading
  ExteriorPowers ExteriorMaps FiniteExteriorPowers EuclideanLinearJacobian
  JacobianUP
  CurrentCoefficientNorms EuclideanTopCurrentMass CurrentTopImageMass
  NormalTopSlab SubgraphGraphMap SubgraphJacobianLinear
  SubgraphGraphDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SubgraphGraphOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation c := (@coordinate_basis R n).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation top := (e_lambda c (ord_tuple n)).
Local Notation VN := (@current_vector_mass R h2 (n + 1) n).
Variable f : Z -> R.

(** Source for [subgraph_graph_orientation]: "<e_1 ^ ... ^ e_n,
    wedge_n Dg(x)>" for x at which Df(x) exists, Federer 4.5.9, proof
    of (1), p. 486, with Dg(x) = iota + e_(n+1) Df(x)
    (subgraph_graph_differential); the value 0 elsewhere (an L^n null
    set, subgraph_differentiable_almost).  Definition. *)
Definition subgraph_graph_orientation (x : Z) : exterior_power X n :=
  if pselect (exists D : Hom Z R^o, has_norm_differential NZ NA setT f x D)
  is left h then exterior_power_map
    (hom_as_linear
      (iota + hom_comp (@subgraph_vertical R n) (projT1 (cid h))))
    n top
  else 0.

(** Source for [subgraph_graph_orientation_value]: wherever Df(x) = D,
    the field is <e_1 ^ ... ^ e_n, wedge_n Dg(x)>, Federer 4.5.9, proof
    of (1), p. 486 (Df(x) is unique, 3.1.1, p. 209).  Supporting
    lemma. *)
Lemma subgraph_graph_orientation_value x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  subgraph_graph_orientation x = exterior_power_map
    (hom_as_linear (iota + hom_comp (@subgraph_vertical R n) D)) n top.
Proof.
move=> hD; rewrite /subgraph_graph_orientation.
case: pselect => [h|hn]; last by exfalso; apply: hn; exists D.
case: (cid h) => /= E hE.
by rewrite (norm_differential_unique hNZ hNA hE hD).
Qed.

(** Source for [subgraph_graph_orientation_mass]: the mass of
    <e_1 ^ ... ^ e_n, wedge_n Dg(x)> is J_n g(x) = (1 + sum_i
    [D_i f(x)]^2)^(1/2), Federer 4.5.9, proof of (1), p. 486 (1.8.1,
    p. 38; 3.2.1, p. 241).  Supporting lemma. *)
Lemma subgraph_graph_orientation_mass x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  VN (subgraph_graph_orientation x) =
    Num.sqrt (1 + \sum_i (D (c i) : R) ^+ 2).
Proof.
move=> hD; rewrite (subgraph_graph_orientation_value hD).
rewrite current_top_image_mass euclidean_top_current_vector_mass_one mulr1.
have [G [hG hJ]] := subgraph_graph_jacobian hD.
rewrite -hJ (norm_differential_unique hNZ
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))) hG
  (subgraph_graph_differential hD)).
by [].
Qed.

(** Source for [subgraph_graph_orientation_undefined]: the field
    vanishes where Df(x) does not exist (an L^n null set), a convention
    of the formalisation for Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma. *)
Lemma subgraph_graph_orientation_undefined x :
  ~ (exists D : Hom Z R^o, has_norm_differential NZ NA setT f x D) ->
  subgraph_graph_orientation x = 0.
Proof.
by move=> hn; rewrite /subgraph_graph_orientation; case: pselect.
Qed.

End SubgraphGraphOrientation.
