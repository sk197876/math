(** Federer (1969), 4.2.29, p. 434. The positive unit fields
    on real coordinate patches of a holomorphic manifold
    agree and supply its distinguished orientation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness
  NormDifferentialUP NormBoundedLinearTopology HolomorphicCoordinateNorm
  ComplexNormUP StandardHermitianCoordinates ComplexEuclideanCoordinates
  HolomorphicSubmanifoldUP HolomorphicSubmanifoldRealCoordinates
  AnalyticSubmanifoldUP ExteriorGrading ExteriorMaps ExteriorNorm
  ExteriorNormNaturality SimpleVectors ComplexOrientation
  TangentConeUP TangentConeLocal IsotropyGroupTopology
  CurrentCoefficientNorms SubmanifoldOrientationUP
  SubmanifoldOrientationOpenRestriction SubmanifoldLocalOrientingField
  HolomorphicTangentOrientation HolomorphicLocalPositiveOrientation
  HolomorphicZeroPositiveUnit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicRegularOrientingField.
Variable R : realType.
Variables n m : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation B := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm B).
Local Notation hNX := (inner_norm_real_norm B).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NC := (@holomorphic_coordinate_norm R n).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation p := (m+m)%N.
Local Notation EV := (exterior_power X p).
Local Notation Vol := (@exterior_norm R h2 X _ B p).
Local Notation hMass := (@current_vector_mass_real_norm R h2 (n+n) p).
Local Notation VT := (real_norm_metric_space hMass).
Local Notation image := (exterior_power_map (hom_as_linear unpair) p).
Local Notation Positive x := (@positive_complex_vector R CX p (image x)).
Variable S : set CX.
Hypothesis hS : @is_holomorphic_submanifold R CX NC hNC m S.
Local Notation SR := (unpair @^-1` S).
Local Notation ST := [the topologicalType of set_type (SR : set XT)].

(** Source for [holomorphic_regular_orienting_field]: the
    distinguished positive unit vectorfield on the regular
    manifold in Federer 4.2.29, p. 434. *)
Theorem holomorphic_regular_orienting_field :
  exists zeta : ST -> VT,
    @is_submanifold_orienting_field R h2 (n+n) p SR zeta /\
    (forall y : ST, Positive (zeta y)) /\
    (forall xi : ST -> VT,
      @is_submanifold_orienting_field R h2 (n+n) p SR xi ->
      (forall y : ST, Positive (xi y)) -> xi = zeta).
Proof.
have hReg := analytic_submanifold_class_one
  (@holomorphic_submanifold_paired_real_coordinates R n m S hS).
pose P (y : ST) (x : VT) := simple x /\ Vol x = 1 /\
  norm_tangent_cone NX SR (set_val y) = [set v | FedererSimple.T x v] /\
  Positive x.
have hUnique (y : ST) (x z : VT) : P y x -> P y z -> x = z.
  move=> [hX [hX1 [hXT hXP]]] [hZ [hZ1 [hZT hZP]]].
  apply: (@holomorphic_positive_tangent_unique R n m h2 x z
    hX hZ hX1 hZ1 _ hXP hZP).
  move=> v; change ([set w | FedererSimple.T x w] v <->
    [set w | FedererSimple.T z w] v).
  by rewrite -hXT -hZT.
have hLocal (y : ST) : exists O : set X, @open XT O /\ O (set_val y) /\
    exists eta : set_type ((SR `&` O) : set XT) -> VT,
    @is_submanifold_orienting_field R h2 (n+n) p (SR `&` O) eta /\
    (forall q : set_type ((SR `&` O) : set XT),
      P (submanifold_orientation_patch_inclusion q) (eta q)).
  have [O [hO [hy [xi hXi]]]] := @submanifold_local_orienting_field R h2
    (n+n) p SR (set_val y) hReg (set_valP y).
  have [eta [hEta hPos]] : exists eta : set_type ((SR `&` O) : set XT) -> VT,
      @is_submanifold_orienting_field R h2 (n+n) p (SR `&` O) eta /\
      forall q : set_type ((SR `&` O) : set XT), Positive (eta q).
    case: (posnP m)=> hm.
    - have hp0 : p = 0%N by rewrite hm.
      exists xi; split=> // q.
      move: (exterior_power_map_simple (hom_as_linear unpair)
        (submanifold_orienting_simple hXi q)).
      move: (image (xi q)); rewrite hp0=> x hx.
      exact: (@holomorphic_zero_simple_positive R CX x hx).
    exact: (@holomorphic_local_positive_orientation R n m h2 S hS O hO xi hXi
  hm).
  exists O; split=> //; split=> //; exists eta; split=> //.
  move=> q; split; first exact: submanifold_orienting_simple hEta q.
  split; first exact: submanifold_orienting_unit hEta q.
  split; last exact: hPos q.
  have hInterior : norm_domain_interior NX O (set_val q).
    apply: (@norm_domain_interior_neighbourhood R X NX hNX O (set_val q)).2.
    exact: open_nbhs_nbhs (conj hO (set_valP q).2).
  change (norm_tangent_cone NX SR (set_val q) =
    [set v | FedererSimple.T (eta q) v]).
  rewrite -(@norm_tangent_open_restriction R X NX SR O
    (set_val q) hInterior).
  exact: submanifold_orienting_tangent hEta q.
have hPoint (y : ST) : exists x, P y x.
  have [O [_ [hO [eta [_ hP]]]]] := hLocal y.
  pose q : set_type ((SR `&` O) : set XT) :=
    exist _ (set_val y) (mem_set (conj (set_valP y) hO)).
  have e : submanifold_orientation_patch_inclusion q = y by apply: val_inj.
  exists (eta q); rewrite -e; exact: hP q.
have [zeta hZeta] := choice hPoint.
have hCont : continuous zeta.
  apply/(@continuousP ST VT zeta)=> V hV.
  rewrite openE=> y hy.
  have [O [hO [hOY [eta [hEta hP]]]]] := hLocal y.
  pose DT := [the topologicalType of set_type ((SR `&` O) : set XT)].
  have hEtaV : @open DT (eta @^-1` V) := (@continuousP DT VT eta).1
    (submanifold_orienting_continuous hEta) V hV.
  have [A hA eA] := hEtaV.
  have hOZ (b : ST) (hOB : O (set_val b)) :
      V (zeta b) <-> A (set_val b).
    pose q : DT := exist _ (set_val b) (mem_set (conj (set_valP b) hOB)).
    have eb : submanifold_orientation_patch_inclusion q = b by apply: val_inj.
    have eEta : eta q = zeta b.
      apply: (hUnique b); last exact: hZeta b.
      rewrite -eb; exact: hP q.
    change (V (zeta b) <-> (set_val @^-1` A) q).
    rewrite eA; change (V (zeta b) <-> V (eta q)).
    by rewrite eEta.
  have hOpen : @open ST (set_val @^-1` (O `&` A)).
    exact: ((@continuousP ST XT set_val).1
      (@set_type_val_continuous XT SR) _ (openI hO hA)).
  have hIn : (set_val @^-1` (O `&` A)) y := conj hOY ((hOZ y hOY).1 hy).
  apply: (filterS _ (open_nbhs_nbhs (conj hOpen hIn))).
  by move=> b [hOB hAB]; exact: (hOZ b hOB).2 hAB.
exists zeta; split.
- constructor; [exact hCont | move=> y; exact: (hZeta y).1 |
    move=> y; exact: (hZeta y).2.1 | move=> y; exact: (hZeta y).2.2.1].
split; first by move=> y; exact: (hZeta y).2.2.2.
move=> xi hXi hPos; apply/funext=> y.
apply: (hUnique y); last exact: hZeta y.
exact: conj (submanifold_orienting_simple hXi y)
  (conj (submanifold_orienting_unit hXi y)
    (conj (submanifold_orienting_tangent hXi y) (hPos y))).
Qed.
End HolomorphicRegularOrientingField.
