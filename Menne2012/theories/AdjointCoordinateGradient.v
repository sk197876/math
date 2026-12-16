(** Menne (2012), Lemmas 7.6 and 7.8, pp. 41–42.
    Rewrite the coordinate weak gradient identity in the form
    used when contracting and regularising the adjoint solution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric Hom FiniteCoordinates NormDifferentialUP NormOpenDomainLaws
  Distributions DistributionIteratedDerivative SymmetricMonomialTuples FieldCoordinateFunctional
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic
  RealSubsetIntegralGraph RealSubsetIntegralAgreement EllipticFiniteTestIntegrals.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevFirstOrderTest.
From Giusti2003 Require Import BoundaryScalarTestRealization.
From Menne2012 Require Import AdjointContractionGradient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointCoordinateGradient.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation U := ([set: E]).
Local Notation hU := (fun x (_ : U x) => @norm_full_domain_interior R X NX x).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I g a := (is_measure_integral Leb (real_total_integrand g) a%:E).
Local Notation IS g a := (is_measure_subset_integral Leb U (real_total_integrand g) a%:E).
Local Notation e := (@coordinate_basis R m).
Local Notation vj := (@coordinate_basis R k).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation D phi := (@menne_adjoint_test_differential R m phi).

Theorem menne_7_8_weak_gradient_from_coordinates (u : X -> Y) (F : X -> H) :
  (forall i j, @has_weak_derivative R m U hU 1%N (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => F x (e i) j)) ->
  @menne_adjoint_has_weak_gradient R m k u F.
Proof.
move=> hWD phi hPhi v alpha _.
have [hClass [K [hK hOff]]] := hPhi.
have [theta hTheta] := @giusti_10_3_scalar_test_representation R m U hU phi K hClass hK
  (fun _ _ => Logic.I) hOff.
have hDiff x := @menne_adjoint_test_differential_actual R m phi hPhi x.
have hPair i j : exists q,
    I (fun x => u x j * D phi x (e i)) q /\ I (fun x => F x (e i) j * phi x) (-q).
  have [_ _ hTest] := hWD i j.
  have [q [hq hQ]] := hTest theta.
  have hD0 x : has_norm_differential NX NS U (tv theta) x (D phi x) by rewrite hTheta.
  have hRe x := @gt_7_22_first_test_derivative R m U hU theta i x (D phi x) Logic.I (hD0 x).
  have hq' : IS (fun x => u x j * D phi x (e i)) q.
    apply: (real_subset_integral_agreement _ hq)=> x hx.
    by rewrite hRe.
  have hI0 g a : IS g a -> I g a.
    apply: (@real_subset_integral_total R E Leb U g g a%:E _ _).1.
    - by move=> x _.
    by move=> x hx; exfalso; exact: hx Logic.I.
  exists q; split; first exact: hI0.
  apply: hI0.
  by move: hQ; rewrite hTheta expr1 mulN1r.
have [r hr] := choice (fun ij : ('I_m * 'I_k)%type => hPair ij.1 ij.2).
pose c (ij : ('I_m * 'I_k)%type) := v ij.1*alpha (vj ij.2).
pose a := \sum_(ij : 'I_m * 'I_k) c ij*r ij.
have hL := @elliptic_finite_test_integrals_sum R E Leb hLeb [the finType of ('I_m * 'I_k)%type]
  (fun ij x => c ij*(u x ij.2*D phi x (e ij.1))) (fun ij => c ij*r ij)
  (fun ij => @real_total_integral_scale R E Leb hLeb _ _ (c ij) (hr ij).1).
have hR := @elliptic_finite_test_integrals_sum R E Leb hLeb [the finType of ('I_m * 'I_k)%type]
  (fun ij x => c ij*(F x (e ij.1) ij.2*phi x)) (fun ij => c ij*(-r ij))
  (fun ij => @real_total_integral_scale R E Leb hLeb _ _ (c ij) (hr ij).2).
have hAlpha w : alpha w = \sum_j w j*alpha (vj j).
  by rewrite -{1}(euclidean_coordinate_expansion w) linear_sum; apply: eq_bigr=> j _; rewrite linearZ.
have hEval (P : Hom X R^o) : P v = \sum_i v i*P (e i).
  change (hom_as_linear P v = \sum_i v i*P (e i)).
  rewrite -{1}(euclidean_coordinate_expansion v) linear_sum.
  by apply: eq_bigr=> i _; rewrite linearZ.
have hFlux (P : H) (j : 'I_k) : (P v) j = \sum_i v i*(P (e i)) j.
  have hE : P v = \sum_i v i*:P (e i).
    change (hom_as_linear P v = \sum_i v i*:P (e i)).
    rewrite -{1}(euclidean_coordinate_expansion v) linear_sum.
    by apply: eq_bigr=> i _; rewrite linearZ.
  pose pro := @field_coordinate_functional R k j.
  change (hom_as_linear pro (P v) = \sum_i v i*(P (e i)) j).
  rewrite hE linear_sum.
  by apply: eq_bigr=> i _; rewrite linearZ.
have eL : (fun x => \sum_(ij : 'I_m * 'I_k) c ij*(u x ij.2*D phi x (e ij.1))) =
    (fun x => D phi x v*alpha (u x)).
  apply: funext=> x; rewrite -(pair_bigA _ (fun i j => c (i,j)*(u x j*D phi x (e i))))
    hEval hAlpha mulr_suml.
  apply: eq_bigr=> i _; rewrite mulr_sumr.
  by apply: eq_bigr=> j _; rewrite /c /=; ring.
have eR : (fun x => \sum_(ij : 'I_m * 'I_k) c ij*(F x (e ij.1) ij.2*phi x)) =
    (fun x => phi x*alpha (F x v)).
  apply: funext=> x; rewrite -(pair_bigA _ (fun i j => c (i,j)*(F x (e i) j*phi x)))
    hAlpha mulr_sumr.
  rewrite exchange_big.
  apply: eq_bigr=> j _; rewrite hFlux mulr_suml mulr_sumr.
  by apply: eq_bigr=> i _; rewrite /c /=; ring.
exists a; split; first by rewrite -eL.
have eA : (\sum_(ij : 'I_m * 'I_k) c ij*(-r ij)) = -a.
  rewrite /a -sumrN.
  by apply: eq_bigr=> ij _; rewrite mulrN.
by move: hR; rewrite eR eA.
Qed.
End AdjointCoordinateGradient.
