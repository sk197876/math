(** Menne (2013), Theorem 3.4 and Lemma 3.6. Scalar classical
    approximants preserve their differential after finite
    assembly into the Euclidean vector and matrix fields. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateTopology EuclideanStiefelInnerSplitting FieldCoordinateExpansion
  FiniteCoordinates Hom HomCompositionDeterminant InnerNorm InnerMetric RealNormUP
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormDifferentialAffineLine NormHigherCurveDerivativeUP NormClassOneFiniteAssembly NormClassOneLinearPostcompose
  DifferenceQuotientBasics SphereIntegralParametric EllipticSymbolOperator EuclideanCoordinateMetric FieldCoordinateFunctional.
From Giusti2003 Require Import DirichletGradientAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorClassicalVectorAssembly.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables (v : 'I_k -> X -> R^o) (P : 'I_k -> X -> Hom X R^o).
Hypothesis hP : forall j, is_norm_class_one_field NX NS U (v j) (P j).
Local Notation V := (fun x : X => [ffun j : 'I_k => v j x]).
Local Notation Q := (fun x : X => @giusti_10_61_assemble_gradient R m k (fun i j => P j x (ex i))).

Theorem menne_3_4_classical_approximation_assembled_gradient :
  is_norm_class_one_field NX NY U V Q.
Proof.
pose E j := @scalar_coefficient_linear_map R Y (ey j).
have hE j : norm_bounded_linear NS NY (E j).
  exists 1; split; first exact ler01.
  by move=> a; rewrite /E /scalar_coefficient_linear_map /= inner_normZ coordinate_basis_inner_norm ?mulr1 ?mul1r.
have hVC j : norm_class_one NX NY U (fun x => E j (v j x)).
  exact: (@norm_class_one_bounded_postcompose R X R^o Y NX NS NY GX GS GY U (v j) (E j)
    (hE j) (ex_intro _ (P j) (hP j))).
have hSum := @norm_class_one_finite_sum R X Y NX NY GX GY U hU [the finType of 'I_k]
  (fun j x => E j (v j x)) hVC.
have eV : (fun x => \sum_j E j (v j x)) = V.
  apply: funext=> x.
  have e : forall j, E j (v j x)=v j x*:ey j by [].
  under eq_bigr do rewrite e.
  symmetry; rewrite -{1}(field_coordinate_expansion (V x)).
  by apply: eq_bigr=> j _; rewrite ffunE.
rewrite eV in hSum.
have [D hD] := hSum.
pose C j := @field_coordinate_functional R k j.
have hC j : norm_bounded_linear NY NS (C j).
  exists 1; split; first exact ler01.
  by move=> y; rewrite /C /field_coordinate_functional /= mul1r; exact: euclidean_coordinate_norm_bound.
have hCols j : is_norm_class_one_field NX NS U (v j) (fun x => hom_comp (C j) (D x)).
  have h := @norm_class_one_linear_postcompose R X Y R^o NX NY NS GX GS U V D (C j) hD (hC j).
  have e : (fun x => C j (V x))=v j.
    by apply: funext=> x; rewrite /C /field_coordinate_functional /= ffunE.
  by rewrite e in h.
have hEvals x i j : U x -> D x (ex i) j = Q x (ex i) j.
  move=> hx.
  have h := @norm_differential_unique R X R^o NX NS GX GS U (v j) x
    (hom_comp (C j) (D x)) (P j x)
    (norm_class_one_differential (hCols j) hx) (norm_class_one_differential (hP j) hx).
  have hE0 := congr1 (fun P0 : Hom X R^o => P0 (ex i)) h.
  by rewrite hom_compE /C /field_coordinate_functional /= in hE0; rewrite giusti_10_61_assembled_gradientE.
have hSame x : U x -> D x=Q x.
  move=> hx; apply: hom_ext=> z.
  rewrite -{1 2}(euclidean_coordinate_expansion z) -!hom_as_linearE !linear_sum.
  apply: eq_bigr=> i _; rewrite !linearZ !hom_as_linearE.
  by congr (_ *: _); apply/ffunP=> j; exact: hEvals.
constructor.
- exact: norm_class_one_zero hD.
- move=> x hx.
  have h := @norm_class_one_differential R X Y NX NY U V D hD x hx.
  by rewrite (hSame x hx) in h.
move=> x hx e he.
have [rho [hR hLoc]] := norm_class_one_continuity hD hx he.
exists rho; split; first exact hR.
by move=> z hz hzR w; rewrite -(hSame (x+z) hz) -(hSame x hx); exact: hLoc.
Qed.
End InteriorClassicalVectorAssembly.
