(** Gilbarg and Trudinger (2001), §7.3 and §7.5, pp. 149 and
    153–154. The weak derivative identities of (7.16) are linear,
    and the Lp condition on each finite derivative is linear as well. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions NormDifferentialUP
  MeasureUP MeasureRestriction MeasureSubsetIntegral MeasureIntegralUP
  RestrictedIntegralIdentity RealSubsetIntegralGraph LatticeL1ApproximationLaws SummableRealFunctionUP SummableRealArithmetic EllipticFiniteTestIntegrals
  SymmetricMultiIndices SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevSpaces SobolevLocalIntegrability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLinearFamilies.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Hypothesis hMass : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation Weak a := (has_weak_derivative hU a).
Local Notation DT := (@distribution_test_space R X R^o NX _ GX GS U hU).
Local Notation test := (@distribution_test_value R X R^o NX _ GX GS U hU).
Local Notation S := (@distribution_smooth_space R X R^o NX _ GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX _ GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX _ GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX _ GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX _ GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX _ GX GS U hU S ev hS D hD).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).

Lemma gt_7_5_weak_derivative_zero i (a : symmetric_indices n i) :
  Weak a (fun _ => 0) (fun _ => 0).
Proof.
have hP : (1 <= p%:E)%E by rewrite lee_fin ltW.
have hL := @total_scalar_lp_zero R T mu hm p%:E hP.
have hLoc := @gt_7_22_lp_locally_integrable R n U p mass _ hp hMass0 hMass hL.
split=> // theta.
have hZ : Sub (fun _ => 0) 0.
  apply: (@real_subset_integral_total R T Leb U (fun _ => 0) (fun _ => 0) 0%E
    (fun _ _ => erefl) (fun _ _ => erefl)).2.
  exact: (@real_total_zero_integral R T Leb hLeb).
exists 0; rewrite mulr0.
have e (f : X -> R) : (fun x : X => 0*f x) = (fun _ => 0 : R).
  by apply: funext=> x; rewrite mul0r.
by rewrite !e.
Qed.

Lemma gt_7_5_weak_derivative_scale i (a : symmetric_indices n i) c (f g : X -> R) :
  L f -> L g -> Weak a f g -> Weak a (fun x => c*f x) (fun x => c*g x).
Proof.
move=> hf hg [_ _ hTest].
have hApp v (hv : L v) := @gt_7_22_lp_locally_integrable R n U p mass _ hp hMass0 hMass
  (@total_scalar_lp_scale R T mu hm p%:E c v hv).
split; [exact: hApp f hf | exact: hApp g hg | move=> theta].
have [y [hy hz]] := hTest theta.
have h1 := @elliptic_test_subset_integral_scale R T Leb hLeb U _ _ c hy.
have h2 := @elliptic_test_subset_integral_scale R T Leb hLeb U _ _ c hz.
have e v (phi : DT) : (fun x : T => c*(v x*test phi x)) = (fun x : T => (c*v x)*test phi x).
  by apply: funext=> x; rewrite mulrA.
rewrite e in h1.
rewrite (e g theta) in h2.
exists (c*y); split; first exact h1.
have eS : (-1)^+i*(c*y) = c*((-1)^+i*y) by ring.
rewrite eS; exact: h2.
Qed.

Local Notation Fam k := (@is_sobolev_derivative_family R n U hU k p).
Local Notation Data k := (@sobolev_derivatives R n k).

Theorem gt_7_5_sobolev_family_affine k c (f g : X -> R) (F G : Data k) :
  Fam k f F -> Fam k g G ->
  Fam k (fun x => c*f x+g x) (fun i a x => c*F i a x+G i a x).
Proof.
move=> [hf hF] [hg hG].
have hL (u v : X -> R) (hu : L u) (hv : L v) := @total_scalar_lp_add R T mu hm p%:E _ v
  (@total_scalar_lp_scale R T mu hm p%:E c u hu) hv.
split; first exact: hL.
move=> i a; split; last exact: hL _ _ (hF i a).2 (hG i a).2.
apply: (@weak_derivative_add R n U hU i a _ _ _ _ _ (hG i a).1).
exact: (@gt_7_5_weak_derivative_scale i a c f (F i a) hf (hF i a).2 (hF i a).1).
Qed.
End SobolevLinearFamilies.
