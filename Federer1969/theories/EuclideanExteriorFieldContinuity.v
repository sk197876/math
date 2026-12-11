(** Federer (1969), 4.1.31, p. 391:
    the exterior image of a continuous
    multivectorfield by the actual continuous
    differential is continuous. The proof
    uses the original finite exterior basis
    and continuous products, rather than
    assuming a new operator-space topology. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology FiniteCoordinates
  Hom RealNormUP NormMetric InnerNorm InnerMetric
  InnerNormedTopology InnerCoordinateContinuity InnerExterior
  InnerExteriorPositivity InnerExteriorBasis HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps
  EuclideanHomOperator EuclideanDifferentialOrientationContinuity
  ExteriorGrading ExteriorIndices FiniteExteriorPowers ExteriorMaps
  ExteriorOperatorEstimate SimpleAdaptedBasis OrthonormalFamilies
  OrthonormalBilinearCoordinates OrthonormalParseval FiniteDualDimension
  LinearBasis CurrentCoefficientNorms CurrentVectorSpaces
  FiniteNormEquivalence HomeomorphismUP ExteriorProductContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory numFieldTopology.Exports numFieldNormedType.Exports
  ArrowAsProduct.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExteriorFieldContinuity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation BE := (@exterior_inner_form R h2 X B hB m).
Local Notation hE := (@exterior_inner_productP R h2 X B hB m).
Local Notation EI := (inner_metric_space hE).
Local Notation H := (real_norm_metric_space (@euclidean_operator_norm_is_norm R n n)).
Local Notation Mass := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable P : topologicalType.
Variable D : P -> Hom X X.
Variable xi : P -> V.

(** Source for [euclidean_exterior_field_inner_continuous]:
    supporting the orienting field on
    f(B) in 4.1.31, p. 391.
    Finite coordinate expansion proves joint
    dependence on the differential and
    arbitrary multivector, including degree zero. *)
Theorem euclidean_exterior_field_inner_continuous :
  continuous (fun p : P => (D p : H)) ->
  continuous (fun p : P => (xi p : EI)) ->
  continuous (fun p : P =>
    (exterior_power_map (hom_as_linear (D p)) m (xi p) : EI)).
Proof.
move=> hD hXi.
pose I : finType := Finite.clone (Lambda n m) _.
pose e := @coordinate_basis R n.
pose eE := fun lambda : I => e_lambda e (val lambda).
have hBasis : is_basis eE := @finite_e_lambda_basis R n X e
  (@coordinate_basisP R n) h2 m.
have hOrthogonal : orthonormal_family B e.
  by move=> i j; rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
have hExterior : orthonormal_family BE eE :=
  @exterior_orthonormal_family R h2 X B hB n e hOrthogonal m.
have hFormula p : exterior_power_map (hom_as_linear (D p)) m (xi p)=
    \sum_(lambda : I) BE (xi p) (eE lambda) *:
      e_lambda (fun i : 'I_m => D p (e (tnth (val lambda) i))) (ord_tuple m).
  rewrite {1}(@orthonormal_basis_vector_expansion R V I eE hBasis (xi p)) linear_sum.
  apply: eq_bigr=> lambda _.
  rewrite linearZ /eE exterior_map_indexed_product indexed_productE.
  by rewrite (@orthonormal_basis_inner_coordinate R V BE hE I eE
    hExterior hBasis lambda (xi p)).
have hSame : (fun p : P =>
      (exterior_power_map (hom_as_linear (D p)) m (xi p) : EI))=
    (fun p : P => \sum_(lambda : I) BE (xi p) (eE lambda) *:
      (e_lambda (fun i : 'I_m => D p (e (tnth (val lambda) i))) (ord_tuple m) : EI)).
  apply: funext=> p; exact: hFormula.
rewrite hSame.
apply: continuous_big; first exact: add_continuous.
move=> lambda _ p; apply: continuousZ.
- have hCoordinate := @inner_coordinate_continuous R V BE hE (eE lambda).
  have hFunctions : (fun q : P => BE (xi q) (eE lambda)) =
      (fun q : P => inner_coordinate hE (eE lambda) (xi q)).
    apply: funext=>q; exact (esym (inner_coordinateE hE (eE lambda) (xi q))).
  rewrite hFunctions; exact (continuous_comp (hXi p) (hCoordinate (xi p))).
- have hFamily : continuous (fun q : P =>
      fun i : 'I_m => (D q (e (tnth (val lambda) i)) : inner_metric_space hB)).
    apply: (@coordinate_family_continuous P [the eqType of 'I_m]
      (fun _ => [the topologicalType of inner_metric_space hB])).
    move=> i q; exact: (continuous_comp (hD q)
      (@euclidean_operator_point_continuous R n n (e (tnth (val lambda) i)) (D q))).
  exact: (continuous_comp (hFamily p)
    (@exterior_product_continuous_orthonormal R h2 X B hB n e
      (@coordinate_basisP R n) hOrthogonal m _)).
Qed.

(** Source for [euclidean_exterior_field_mass_continuous]:
    retain the actual finite-dimensional
    current coefficient topology in 4.1.31,
    p. 391. The already proved
    equivalence of norms transfers the
    preceding polynomial continuity to mass. *)
Theorem euclidean_exterior_field_mass_continuous :
  continuous (fun p : P => (D p : H)) ->
  continuous (fun p : P => (xi p : Mass)) ->
  continuous (fun p : P =>
    (exterior_power_map (hom_as_linear (D p)) m (xi p) : Mass)).
Proof.
move=> hD hXi.
have [d [e he]] := @current_vector_finite_basis R h2 n m.
pose hIdentity := @finite_norm_inner_homeomorphism R V BE hE d e he
  (@current_vector_mass R h2 n m) (@current_vector_mass_real_norm R h2 n m).
have hFromMass : continuous (fun v : Mass => (v : EI)) :=
  homeomorphism_inverse_continuous hIdentity.
have hToMass : continuous (fun v : EI => (v : Mass)) :=
  homeomorphism_continuous hIdentity.
have hXiInner : continuous (fun p : P => (xi p : EI)).
  move=> p; exact (@continuous_comp P Mass EI (fun q => (xi q : Mass))
    (fun v : Mass => (v : EI)) p (hXi p)
    (@hFromMass (xi p))).
have hImage := euclidean_exterior_field_inner_continuous hD hXiInner.
move=> p; exact (@continuous_comp P EI Mass
  (fun q => (exterior_power_map (hom_as_linear (D q)) m (xi q) : EI))
  (fun v : EI => (v : Mass)) p (hImage p)
  (@hToMass _)).
Qed.
End ExteriorFieldContinuity.
