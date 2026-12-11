(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    pull back an arbitrary real simple tangent
    density through an injective differential chart.
    Use the normalized top differential word of
    3.2.25, p. 261, and the original
    proportionality theorem of 1.6.1, p. 24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import CoordinateProjection
  ModuleQuotient Hom TensorUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps InnerProductUP
  InnerNorm InnerExterior InnerExteriorPositivity InnerUnitNormalization
  ExteriorGrading ExteriorMaps ExteriorOperatorEstimate FiniteExteriorPowers
  ExteriorNorm OrthonormalFamilies AssociatedSubspace SimpleElementary
  SimpleProportionality EuclideanLinearJacobian EuclideanCartesianLinear
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  InnerUnitScalarCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ChartPullbackAlgebra.
Variable R:realType.
Variables m n:nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation B := (@exterior_inner_form R h2 Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation hB := (@exterior_inner_productP R h2 Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation N := (exterior_norm h2 (@euclidean_inner_productP R n)).
Local Notation omega := (e_lambda (@coordinate_basis R m) (ord_tuple m)).

(** Source for [rectifiable_chart_scalar_coefficient]: the arbitrary
    signed real multiplicity in the first transfer
    display of 4.1.30, p. 388, on
    the unit line determined by the actual chart. *)
Definition rectifiable_chart_scalar_coefficient
    (D:Hom X Y) (xi:exterior_power Y m):R:=
  B xi (euclidean_differential_orientation D).

(** Source for [rectifiable_chart_scalar_reconstruction]: the field
    associated with the chart tangent is a
    real multiple of its original unit orientation,
    by 1.6.1, p. 24, used in
    4.1.30, p. 388. The zero input
    is handled separately without assuming it simple. *)
Theorem rectifiable_chart_scalar_reconstruction (D:Hom X Y)
    (xi:exterior_power Y m):
  injective D->
  (xi!=0->simple xi /\ [set v|FedererSimple.T xi v]=range D)->
  xi=rectifiable_chart_scalar_coefficient D xi*:
    euclidean_differential_orientation D /\
  `|rectifiable_chart_scalar_coefficient D xi|=N xi.
Proof.
move=>hInjective hXi.
pose u:=euclidean_differential_orientation D.
have[hSimple hUnit]:=euclidean_differential_orientation_unit_simple hInjective.
have hUnit':inner_norm hB u = 1:=hUnit.
have hSpan:exists c:R,xi=c*:u.
  case:(eqVneq xi 0)=>[->|hNonzero].
  - exists 0%R;by rewrite scale0r.
  - have[_ hTangent]:=hXi hNonzero.
    have hUAssociated:[set v|FedererSimple.T u v]=range D.
      exact:euclidean_differential_orientation_associated hInjective.
    have hUNonzero:u!=0.
      by rewrite -(inner_norm_eq0 hB) hUnit' oner_eq0.
    have hSame:forall v,FedererSimple.T xi v<->FedererSimple.T u v.
      move=>v;change ([set z|FedererSimple.T xi z] v<->[set z|FedererSimple.T u z] v).
      by rewrite hTangent hUAssociated.
    have[c [_ hC]]:=(@simple_associated_equal R h2 Y m xi u hNonzero
      hUNonzero hSimple).1 hSame.
    by exists c.
exact:(@inner_unit_scalar_coefficient R (exterior_power Y m) B hB u xi hUnit' hSpan).
Qed.

(** Source for [rectifiable_chart_pullback_algebra]: the exact
    source density equation Lambda_m Df zeta=J_m f xi
    in 4.1.30, p. 388, with its
    L1 norm identity. Arbitrary signed real coefficients
    and the empty top word are included. *)
Theorem rectifiable_chart_pullback_algebra (D:Hom X Y)
    (xi:exterior_power Y m):
  injective D->
  (xi!=0->simple xi /\ [set v|FedererSimple.T xi v]=range D)->
  let zeta:=rectifiable_chart_scalar_coefficient D xi*:omega in
  exterior_power_map (hom_as_linear D) m zeta=
    euclidean_linear_jacobian m D*:xi /\
  exterior_norm h2 (@euclidean_inner_productP R m) zeta=N xi.
Proof.
move=>hInjective hXi zeta.
have[hReconstruct hNorm]:=rectifiable_chart_scalar_reconstruction hInjective hXi.
have hPositive:=(@euclidean_linear_jacobian_top_positive R m n D).2 hInjective.
have hNonzero:euclidean_linear_jacobian m D!=0:=lt0r_neq0 hPositive.
have hWord:exterior_power_map (hom_as_linear D) m omega=
    euclidean_differential_top_word D.
  exact:exterior_map_indexed_product.
have hWordScale:euclidean_linear_jacobian m D*:
    euclidean_differential_orientation D=euclidean_differential_top_word D.
  rewrite /euclidean_differential_orientation /inner_unit_normalization.
  change (euclidean_linear_jacobian m D *:
    ((N (euclidean_differential_top_word D))^-1 *: euclidean_differential_top_word D) =
    euclidean_differential_top_word D).
  rewrite /euclidean_differential_top_word -euclidean_linear_jacobian_top_word.
  by rewrite scalerA mulfV // scale1r.
have hOmega:exterior_norm h2 (@euclidean_inner_productP R m) omega = 1.
  apply:orthonormal_product_unit_norm.
  by move=>i j;rewrite euclidean_inner_basis /coordinate_basis ffunE eq_sym.
split.
- transitivity (euclidean_linear_jacobian m D *:
      (rectifiable_chart_scalar_coefficient D xi *: euclidean_differential_orientation D)).
  + pose c := rectifiable_chart_scalar_coefficient D xi.
    pose j := euclidean_linear_jacobian m D.
    pose u := euclidean_differential_orientation D.
    have hSwap : c *: (j *: u) = j *: (c *: u).
      by rewrite !scalerA (mulrC c j).
    rewrite /zeta linearZ.
    have hMapped := congr1 (fun v : exterior_power Y m => c *: v)
      (eq_trans hWord (esym hWordScale)).
    exact (eq_trans hMapped hSwap).
  + exact (congr1 (fun v : exterior_power Y m => euclidean_linear_jacobian m D *: v)
       (esym hReconstruct)).
- by rewrite /zeta exterior_norm_scale hOmega mulr1 hNorm.
Qed.
End ChartPullbackAlgebra.
