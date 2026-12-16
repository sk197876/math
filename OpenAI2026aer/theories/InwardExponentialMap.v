(** OpenAI (2026), Proposition 7.4. A local exponential map for a quadratic equation *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
From Federer Require Import NormBoundedBilinearUP BoundedBilinearContinuity
  ContinuousOperatorUP NormOperatorNormUP.
From Federer Require Import NormHigherCurveDerivativeUP
  NormDifferentialLocal NormDifferentialLinear NormOpenDomainLaws
  NormDifferentialConvexBound NormedPrimitiveCell NormDifferentialArithmetic
  NormDifferentialSubtraction.
From OpenAI2026aer Require Import InwardPathLinear.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerNorm MetricSubsetCorestriction ProductInnerDifferential.
From OpenAI2026aer Require Import InwardPathDerivative InwardPathTime.
From OpenAI2026aer Require Import InwardPathIntegral.
From Federer Require Import NormDiffeomorphismUP NormRegularity NormRegularityOperations.
From OpenAI2026aer Require Import InwardPathEquation InwardPathEndpoint InwardPathCurve.
From Federer Require Import EuclideanOwnNormCompleteness.
From Federer Require Import TensorUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardExponentialMap.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation gx := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Local Notation t1 := (@aer_inward_final R).
Local Notation const := (@aer_inward_path_inclusion R X NX gx).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation ball r := [set v | NX v < r].
Variables (Y Z : lmodType R) (NY : Y -> R) (NZ : Z -> R)
  (gy : is_real_norm NY) (gz : is_real_norm NZ).
Variables (A : set X) (j : nat) (h : X -> Z) (B : Z -> X -> Y) (D : Y -> X -> X).
Hypotheses (jp : (0 < j)%N) (origin : A 0) (ch : norm_class gx gz A h j)
  (bb : norm_bounded_bilinear NZ NX NY B) (bd : norm_bounded_bilinear NY NX NX D).
Local Notation curve := (@aer_inward_geodesic_curve R X NX Y Z A h B D).


(** Source for [aer_inward_exponential_map]: blueprint ce:weights.
    The exponential map for a quadratic equation with coefficients
    of class j is a local diffeomorphism of class j. Its radial
    curves solve the equation on the whole unit interval. *)
Theorem aer_inward_exponential_map :
  exists (a : R) (E J : X -> X),
    [ /\ 0 < a, E 0 = 0, J 0 = 0, is_norm_diffeomorphism gx gx (ball a)
      (E @` ball a) E J j &
      [ /\ has_norm_differential NX NX (ball a) E 0 Id,
        E @` ball a `<=` A & forall v, ball a v -> curve E v ] ].
Proof.
have complete := @euclidean_own_norm_complete R m.
have [H [bh integral]] := @aer_inward_path_euclidean_integration R m.
have [K [r [g [rp law g0 inv dg]]]] :=
  @aer_inward_path_equation R X NX gx Y Z NY NZ gy gz A j h B D H
    jp origin ch bb bd bh complete.
pose U := (fun u => u + H (K u)) @` [set u | N u < r].
have nil : U 0 := norm_domain_interior_member G (norm_differential_interior dg).
have cg := norm_diffeomorphism_inverse_class inv.
have [a [J [ap room j0 dif dj]]] :=
  @aer_inward_endpoint_inverse R X NX gx U j H g bh integral jp nil cg g0 dg complete.
have [ce e0 de] := @aer_inward_endpoint_map R X NX gx U j H g bh integral nil cg g0 dg.
pose E := fun v => ev (H (g (const v))) t1.
exists a, E, J; split=> //.
split.
- have small : ball a 0 by rewrite /= (real_seminorm_zero gx.1).
  have od := (norm_class_continuous (norm_diffeomorphism_forward_class dif) small).1.
  exact (norm_differential_restrict (fun v hv => conj I (room v hv)) od de).
- move=> y [v hv <-].
  exact (law _ (norm_diffeomorphism_inverse_maps inv (room _ hv)) t1).1.
move=> v hv.
exact (@aer_inward_geodesic_equation R X NX gx Y Z A j h B D H K r g bb.1 bd.1
  integral law inv v (room _ hv)).
Qed.
End InwardExponentialMap.
