(** Giusti (2003), section 10.2, (10.39).  The centre of each
    column is its actual mean. The sum of the centred moments
    therefore minimizes the Hessian moment over constant arrays. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities Hom MeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP EllipticFiniteTestIntegrals RadialHolderExtensionPolar.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryGradientMeanComparison BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHessianCentredMoment.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation HT := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation sq F := (fun x => (inner_norm hH (F x))^+2).
Local Notation full G := (fun x => \sum_(i < m) sq (G i) x).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M F := (is_measure_measurable_function mu (partial_function_total (F : E -> HT))).
Local Notation I f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variable H0 : 'I_m -> E -> H.
Local Notation shift L := (fun i x => H0 i x-L i).
Variable mass : R.
Hypotheses (hMass : 0 < mass) (hMassE : mu setT=mass%:E) (hH0 : forall i, M (H0 i)).

Theorem giusti_10_39_centred_hessian_moment_minimizer b :
  I (full H0) b ->
  exists (L0 : 'I_m -> H) q,
    I (full (shift L0)) q /\ 0 <= q /\
    forall L a, I (full (shift L)) a -> q <= a.
Proof.
move=> hb.
have [q [hq _]] := @giusti_10_39_hessian_column_moments R E m k mu hm H0 b hH0 hb.
have hLocal i L a (ha : I (sq (shift L i)) a) :=
  @giusti_10_27_gradient_mean_comparison R m k E mu hm (H0 i) mass a (L i) hMass hMassE (hH0 i) ha.
have hExists i : exists p : ('I_m -> 'I_k -> R)*R,
    (forall l j, I (fun x => H0 i x (e l) j) (p.1 l j*mass)) /\
    I (sq (fun x => H0 i x-build p.1)) p.2.
  have he : sq (shift (fun _ => 0) i) = sq (H0 i) by apply: funext=> x; rewrite subr0.
  have hi : I (sq (shift (fun _ => 0) i)) (q i) by rewrite he; exact: hq i.
  have [avg [a [hA [ha _]]]] := @hLocal i (fun _ => 0) (q i) hi.
  by exists (avg,a).
have [p hp] := choice hExists.
pose L0 i := build (p i).1.
exists L0,(\sum_i (p i).2); split.
- exact: (@elliptic_finite_test_integrals_sum R E mu hm 'I_m (fun i => sq (shift L0 i)) _ (fun i => (hp i).2)).
split.
- apply: sumr_ge0=> i _.
  have hi := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 _) (hp i).2.
  by rewrite lee_fin in hi.
move=> L a ha.
have hM i := @giusti_10_39_shifted_column_measurable R E m k mu hm (H0 i) (L i) (hH0 i).
have [d [hd <-]] := @giusti_10_39_hessian_column_moments R E m k mu hm (shift L) a hM ha.
apply: ler_sum=> i _.
have [avg [ai [hMean [hAi hB]]]] := @hLocal i L (d i) (hd i).
have eMean : avg=(p i).1.
  apply: funext=> l; apply: funext=> j.
  have hMass0 : mass != 0 by rewrite gt_eqF.
  have h := EFin_inj (measure_integral_unique (hMean l j) ((hp i).1 l j)).
  exact: (@mulIf R mass hMass0 _ _ h).
rewrite eMean in hAi.
by rewrite (EFin_inj (measure_integral_unique (hp i).2 hAi)).
Qed.
End InteriorHessianCentredMoment.
