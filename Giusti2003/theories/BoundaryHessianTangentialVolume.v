(** Giusti (2003), Theorem 10.3, (10.11).
    Apply Gilbarg–Trudinger's difference-quotient criterion to
    every tangential derivative of the weak gradient, and sum
    the resulting quadratic bounds on the cutoff plateau. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormDifferentialUP DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundarySquareRestriction BoundaryQuotientComponentBound
  BoundaryPatchTangentialDerivative BoundaryTangentialGradientMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianTangentialVolume.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation normal := (@coordinate_head R n).
Local Notation e := (@coordinate_basis R n.+1).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Variable U : set E.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hUH : U `<=` half).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation nu := (measure_restrict Leb half).
Local Notation I gamma g a := (is_measure_integral gamma (real_total_integrand g) a%:E).
Local Notation M gamma f := (is_measure_measurable_function gamma (partial_function_total (f : E -> HT))).
Local Notation LP := (total_scalar_lp mu (2:R)%:E).
Local Notation Norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Variable G : X -> H.
Variable eta : X -> R^o.
Local Notation d s := (lift ord0 s).
Local Notation D s t := (fun x => eta x*:difference_quotient_dir G (e (d s)) t x).
Local Notation diff s := (gt_one_coordinate_multiindex (d s)).
Local Notation entry i j := (fun x => G x (e i) j).
Local Notation J := [the finType of ('I_n * 'I_n.+1 * 'I_k)%type].
Local Notation value w x := (\sum_(ij : J) (w ij.1.1 ij.1.2 ij.2 x)^+2).

Theorem giusti_10_3_tangential_hessian_from_volume_bounds (mass step g B : R) :
  0 <= mass -> mu setT=mass%:E -> 0 < step -> 0 <= B ->
  M nu G -> I nu (SqH G) g -> (forall x, U x -> eta x = 1) ->
  (forall s t, 0 < t -> t < step -> M nu (D s t) /\
    exists h, I nu (SqH (D s t)) h /\ h <= B) ->
  exists W : 'I_n -> 'I_n.+1 -> 'I_k -> X -> R,
    (forall s i j, LP (W s i j) /\ has_weak_derivative hU (diff s) (entry i j) (W s i j)) /\
    exists q, I mu (fun x => value W x) q /\ q <= (n*n.+1*k)%:R*B.
Proof.
move=> hm0 hmE hs hB hG hg hEta hTest.
have [hGM [c [hc hcB]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb
  hLeb half U hUH hUM G g hG hg.
have hc0e := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (NH (G x))) hc.
have hc0 : 0 <= c by move: hc0e; rewrite lee_fin.
have hLp i j := (@giusti_10_3_square_moment_entry_bound R E n.+1 k mu hm G hGM c (Num.sqrt c)
  i j (sqrtr_ge0 _) hc ltac:(by rewrite sqr_sqrtr)).1.
have hEach (ij : J) : exists w : X -> R, LP w /\ Norm w <= Num.sqrt B /\
    has_weak_derivative hU (diff ij.1.1) (entry ij.1.2 ij.2) w.
  apply: (@giusti_10_3_tangential_component_from_patch_estimate R n.+1 k U half hU hUM hUH
    G eta (fun _ _ => 0) (d ij.1.1) ij.1.2 ij.2 mass (Num.sqrt B) step
    hm0 hmE (sqrtr_ge0 _) hs (hLp _ _) hEta (fun _ _ _ => erefl _))=> t ht htS.
  have eD : @giusti_10_1_cutoff_gradient R E H eta
      (fun x => t^-1 *: (G (x+t*:e (d ij.1.1))-G x)) (fun _ => 0) = D ij.1.1 t.
    by apply: funext=> x; rewrite /giusti_10_1_cutoff_gradient addr0.
  have [hM [r [hr hR]]] := hTest ij.1.1 t ht htS.
  have hR' : r <= (Num.sqrt B)^+2 by rewrite sqr_sqrtr.
  have hi : is_measure_integral nu (real_total_integrand (SqH
      (@giusti_10_1_cutoff_gradient R E H eta
        (fun x => t^-1 *: (G (x+t*:e (d ij.1.1))-G x)) (fun _ => 0)))) r%:E by rewrite eD.
  have hmD : M nu (@giusti_10_1_cutoff_gradient R E H eta
      (fun x => t^-1 *: (G (x+t*:e (d ij.1.1))-G x)) (fun _ => 0)) by rewrite eD.
  exact: (conj hmD (ex_intro _ r (conj hi hR'))).
have [w hw] := choice hEach.
pose W s i j := w (s,i,j).
exists W; split.
- move=> s i j; exact: (conj (hw (s,i,j)).1 (hw (s,i,j)).2.2).
have [q [hq hQ]] := @giusti_10_3_finite_quadratic_moment R E J mu hm w (Num.sqrt B)
  (sqrtr_ge0 _) (fun ij => conj (hw ij).1 (hw ij).2.1).
have eqW : (fun x => value W x) = fun x => \sum_(ij : J) (w ij x)^+2.
  by apply: funext=> x; apply: eq_bigr=> ij _; case: ij=> [[s i] j].
exists q; split; first by rewrite eqW.
by rewrite card_prod card_prod !card_ord sqr_sqrtr in hQ.
Qed.
End BoundaryHessianTangentialVolume.
