(** Hajłasz (2000), Theorem 12, p. 237, second assertion (n <= m):
    the area formula for a Sobolev map f in W^{1,p}(R^n,R^m), for
    non-negative L^n measurable g and for g with g Jf summable, on the
    complement of the null set A = R^n ∖ ⋃ F_i. The proof follows
    Hajłasz (2000), p. 238: Kirszbraun's extension, Federer (1969),
    2.10.43, p. 201, the area formula of Federer 3.2.3 and 3.2.5,
    pp. 243–244, the agreement of the Jacobians (blueprint, Lemma 6.2)
    and monotone convergence (blueprint, Theorems 6.3 and 6.4). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric RealNormUP NormMetric
  NormDifferentialUP HilbertFormCompactness EuclideanLebesgueDimensions
  EuclideanLebesgueBoxes TopologicalBorel LipschitzUP KirszbraunTheorem
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureAlmostUP
  MeasurableFunctionUP NonnegativeSum ExtendedRealOrderTopology
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure
  FibreNonnegativeSum EuclideanLinearJacobian EuclideanJacobianMeasurable
  FibreNumericalIntegrand TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevVectorMaps.
From Hajlasz2000 Require Import HajlaszAreaFormula HajlaszJacobianAgreement.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Theorem12Area.
Variables (R : realType) (n m : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hY := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R TY n).
Variable hU : forall x : XT, setT x -> norm_domain_interior NX setT x.
Variables (p : R) (f : X -> Y) (Df : X -> Hom X Y).
Hypothesis hf : is_vector_sobolev_map hU p f Df.
Local Notation Jf x := (euclidean_linear_jacobian n (Df x)).

(** Source for [hajlasz_theorem_12_area_nonnegative]: Hajłasz (2000),
    Theorem 12, p. 237, for non-negative L^n measurable g, with the
    proof on p. 238; blueprint, Theorem 6.3. *)
Theorem hajlasz_theorem_12_area_nonnegative (F : nat -> set T) (g : X -> R) :
  (forall i, closed (F i)) -> (forall i, F i `<=` F i.+1) ->
  Leb (~` \bigcup_i F i) = 0%E ->
  (forall i, is_metric_lipschitz (F i) (f : T -> TY)) ->
  (forall x, 0 <= g x) ->
  is_measure_measurable_function Leb (real_total_integrand g) ->
  exists a : \bar R,
    is_measure_integral Leb (real_total_integrand (fun x => g x*Jf x)) a /\
    is_measure_integral H (partial_function_total (fibre_nonnegative_sum f
      (fun x => if x \in ~` \bigcup_i F i then 0%E else (g x)%:E))) a.
Proof.
move=> hFc hFm hnull hLip hg0 hg.
have hpiece k : exists a : \bar R,
    is_measure_integral Leb (partial_function_total (fun x =>
      if x \in F k then (g x*Jf x)%:E else 0%E)) a /\
    is_measure_integral H (partial_function_total (fun y =>
      nonnegative_sum ([set x | f x = y] `&` F k) (fun x => (g x)%:E))) a.
  have [phi [hphi [hag _]]] := federer_2_10_43 (hLip k).
  apply: (hajlasz_area_piece_jacobian _ hphi hag hg0 hg).
    exact: euclidean_borel_measurable (closed_borel_set (hFc k)).
  exact: (hajlasz_jacobian_agreement (proj1 hf) hphi hag).
have [a ha] := choice hpiece.
apply: (hajlasz_area_assembly hFm hnull hg0 _ (fun k => (ha k).1)
  (fun k => (ha k).2)).
by move=> x; exact: euclidean_linear_jacobian_nonnegative.
Qed.
(** Source for [hajlasz_theorem_12_area_summable]: Hajłasz (2000),
    Theorem 12, p. 237, for L^n measurable g with g Jf summable, from
    the non-negative case for g^+ and g^- and Federer 2.4.4(3)(4)(6),
    p. 82; blueprint, Theorem 6.4. *)
Theorem hajlasz_theorem_12_area_summable (F : nat -> set T) (g : X -> R) :
  (forall i, closed (F i)) -> (forall i, F i `<=` F i.+1) ->
  Leb (~` \bigcup_i F i) = 0%E ->
  (forall i, is_metric_lipschitz (F i) (f : T -> TY)) ->
  is_measure_measurable_function Leb (real_total_integrand g) ->
  is_measure_summable Leb (real_total_integrand (fun x => g x*Jf x)) ->
  exists a : R,
    is_measure_integral Leb (real_total_integrand (fun x => g x*Jf x)) a%:E /\
    is_measure_integral H (fibre_numerical_integrand f
      (fun x => if x \in ~` \bigcup_i F i then 0%E else (g x)%:E)) a%:E.
Proof.
move=> hFc hFm hnull hLip hg [c hc].
have hgp x : 0 <= Num.max (g x) 0 by rewrite le_max lexx orbT.
have hgn x : 0 <= Num.max (- g x) 0 by rewrite le_max lexx orbT.
have [P [hPL hPH]] := hajlasz_theorem_12_area_nonnegative hFc hFm hnull hLip
  hgp (hajlasz_positive_part_measurable hg).
have [N [hNL hNH]] := hajlasz_theorem_12_area_nonnegative hFc hFm hnull hLip
  hgn (hajlasz_negative_part_measurable hg).
exists c; split=> //.
apply: (hajlasz_area_signed _ hc hPL hNL hPH hNH).
by move=> x; exact: euclidean_linear_jacobian_nonnegative.
Qed.
End Theorem12Area.

