(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.10 (lem:structure), display (eq:structure:area):

      ∫_A ψ |J u| dL^n = ∫ Σ_{x ∈ A ∩ u^{-1}[{y}]} ψ(x) dH^n y

    whenever ψ is non-negative and L^n ⌞ A measurable, or L^n ⌞ A
    measurable with ψ |J u| L^n ⌞ A summable. It follows from the area
    formula for Sobolev maps of Hajłasz (2000), Theorem 12, p. 237,
    applied to the map f that equals ζ u on U and 0 elsewhere, and to the
    functions equal to ψ on A and to 0 elsewhere. The sums are written as
    sums over u^{-1}[{y}] of the function equal to ψ on A and to 0
    elsewhere, Federer 2.1.1, p. 52. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness EuclideanLebesgueDimensions PartialFunctionUP
  PartialFunctionBasic PartialFunctionExtensionality MeasureUP
  MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  HausdorffMeasure LipschitzUP NonnegativeSum NonnegativeSumSupport
  NonnegativeSumRestriction NumericalSum NumericalSumValues
  NumericalSumZeroOffSet FibreNonnegativeSum FibreNumericalIntegrand
  EuclideanLinearJacobian NormDifferentialUP.
From GT2001 Require Import SobolevVectorMaps.
From Hajlasz2000 Require Import HajlaszTheorem12Area.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysWeakSolution.
From Kolasinski2026 Require Import HsysStructureCutoff HsysStructureSets.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FibreTransfer.
Variables (R : realType) (I : choiceType) (Y : Type).

(** Source for [hsys_nonnegative_sum_zero_off]: Federer 2.1.1(3), p. 52:
    summands vanishing off A may be deleted. *)
Lemma hsys_nonnegative_sum_zero_off (D A : set I) (h : I -> \bar R) :
  (forall x, ~ A x -> h x = 0%E) ->
  nonnegative_sum D h = nonnegative_sum (D `&` A) h.
Proof.
move=> hoff; rewrite -nonnegative_sum_restrict; apply: nonnegative_sum_ext.
move=> x _; case: (pselect (A x)) => hx; first by rewrite (mem_set hx).
by rewrite memNset // hoff.
Qed.

(** Source for [hsys_fibre_set_transfer]: if p = q on A, then
    A ∩ p^{-1}[{y}] = A ∩ q^{-1}[{y}]. *)
Lemma hsys_fibre_set_transfer (p q : I -> Y) (A : set I) y :
  (forall x, A x -> p x = q x) ->
  [set x | p x = y] `&` A = [set x | q x = y] `&` A.
Proof.
move=> hpq; apply/seteqP; split=> x [hx hA]; split=> //=.
  by rewrite -hpq.
by rewrite hpq.
Qed.

(** Source for [hsys_fibre_nonnegative_transfer]: Federer 2.1.1(3), p. 52:
    if h vanishes off A and p = q on A, the fibre sums of h over p and q
    agree. *)
Lemma hsys_fibre_nonnegative_transfer (p q : I -> Y) (A : set I)
    (h : I -> \bar R) :
  (forall x, A x -> p x = q x) -> (forall x, ~ A x -> h x = 0%E) ->
  fibre_nonnegative_sum p h = fibre_nonnegative_sum q h.
Proof.
move=> hpq hoff; apply: funext => y; rewrite /fibre_nonnegative_sum.
rewrite (hsys_nonnegative_sum_zero_off _ hoff).
by rewrite (hsys_nonnegative_sum_zero_off [set x | q x = y] hoff)
  (hsys_fibre_set_transfer _ hpq).
Qed.

(** Source for [hsys_fibre_numerical_transfer]: Federer 2.1.1(4), p. 52:
    the same for the numerical sums. *)
Lemma hsys_fibre_numerical_transfer (p q : I -> Y) (A : set I)
    (h : I -> \bar R) :
  (forall x, A x -> p x = q x) -> (forall x, ~ A x -> h x = 0%E) ->
  fibre_numerical_integrand p h = fibre_numerical_integrand q h.
Proof.
move=> hpq hoff; apply: partial_function_graph_extensionality => y z.
rewrite !fibre_numerical_integrand_graph.
have hz (r : I -> Y) : numerical_sum [set x | r x = y] h =
    numerical_sum ([set x | r x = y] `&` A) h.
  by apply: numerical_sum_zero_off_set => x _; exact: hoff.
by rewrite (hz p) (hz q) (hsys_fibre_set_transfer _ hpq).
Qed.

(** Source for [hsys_fibre_cut_nonnegative]: Federer 2.1.1(3), p. 52:
    Σ_{x ∈ u^{-1}[{y}]} 1_A(x) ψ(x) = Σ_{x ∈ A ∩ u^{-1}[{y}]} ψ(x). *)
Lemma hsys_fibre_cut_nonnegative (p : I -> Y) (A : set I) (psi : I -> R) y :
  fibre_nonnegative_sum p (fun x => if x \in A then (psi x)%:E else 0%E) y =
  nonnegative_sum (A `&` [set x | p x = y]) (fun x => (psi x)%:E).
Proof. by rewrite /fibre_nonnegative_sum nonnegative_sum_restrict setIC. Qed.

(** Source for [hsys_fibre_cut_numerical]: Federer 2.1.1(4), p. 52: the
    same for the numerical sums. *)
Lemma hsys_fibre_cut_numerical (p : I -> Y) (A : set I) (psi : I -> R) y z :
  partial_function_graph (fibre_numerical_integrand p
    (fun x => if x \in A then (psi x)%:E else 0%E)) y z <->
  numerical_sum (A `&` [set x | p x = y]) (fun x => (psi x)%:E) = Some z.
Proof.
rewrite fibre_numerical_integrand_graph.
rewrite (@numerical_sum_zero_off_set R I _ A); last first.
  by move=> x _ hx; rewrite memNset.
rewrite setIC (@numerical_sum_ext R I _ _ (fun x => (psi x)%:E)) //.
by move=> x [hx _]; rewrite (mem_set hx).
Qed.

End FibreTransfer.

Section StructureArea.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation NZ := (inner_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation HN := (@hausdorff_measure R TZ n).

Variables (u : X -> Z) (Du : X -> Hom X Z) (R0 kappa rho : R).
Variables (f : X -> Z) (Df : X -> Hom X Z) (F : nat -> set T).
Hypothesis hf : is_vector_sobolev_map (@hsys_whole_interior R n) n%:R f Df.
Hypothesis hfu : forall x, hsys_ball 0 rho x -> f x = u x /\ Df x = Du x.
Hypothesis hFc : forall i, closed (F i).
Hypothesis hFm : forall i, F i `<=` F i.+1.
Hypothesis hFN : Leb (~` \bigcup_i F i) = 0%E.
Hypothesis hFL : forall i, is_metric_lipschitz (F i) (f : T -> TZ).

Local Notation A := (hsys_structure_A u Du R0 kappa rho F).
Local Notation Ju x := (NZ (hsys_map_J Du x)).
Local Notation cut psi := (hsys_structure_cut A psi).
Local Notation cutE psi := (fun x => if x \in A then (psi x)%:E else 0%E).

(** Source for [hsys_structure_A_ball]: A ⊆ P ⊆ U(0, ρ). *)
Lemma hsys_structure_A_ball x : A x -> hsys_ball 0 rho x.
Proof. by case=> -[]. Qed.

(** Source for [hsys_structure_area_jacobian]: Kolasiński (2026), proof
    of 3.10, "recalling that f = u on A": g |J f| = g |J u| for the
    function g equal to ψ on A and to 0 elsewhere, since Df = Du on
    U(0, ρ) ⊇ A, and |J(Du(x))| is the Jacobian of Federer 3.2.1
    ([hsys_J_norm]). *)
Lemma hsys_structure_area_jacobian (psi : X -> R) :
  (fun x => cut psi x * euclidean_linear_jacobian n (Df x)) =
  (fun x => cut psi x * Ju x).
Proof.
apply: funext => x; rewrite /hsys_structure_cut.
case: (pselect (A x)) => hx; last by rewrite memNset // !mul0r.
rewrite (mem_set hx) /hsys_map_J hsys_J_norm.
by rewrite (hfu (hsys_structure_A_ball hx)).2.
Qed.

(** Source for [hsys_structure_area_integrand]: Kolasiński (2026), proof
    of 3.10: since A ⊆ ⋃_i F_i, the integrand of Hajłasz (2000),
    Theorem 12, for g equal to ψ on A and to 0 elsewhere is the
    function equal to ψ on A and to 0 elsewhere. *)
Lemma hsys_structure_area_integrand (psi : X -> R) :
  (fun x => if x \in ~` \bigcup_i F i then 0%E else (cut psi x)%:E) =
  cutE psi.
Proof.
apply: funext => x; rewrite /hsys_structure_cut.
case: (pselect (A x)) => hx.
  have [_ hF] := hx.
  have hn : x \notin ~` \bigcup_i F i by apply/negP => /set_mem; apply.
  by rewrite (negbTE hn) (mem_set hx).
by rewrite (memNset hx); case: ifP.
Qed.

(** Source for [hsys_structure_area_nonnegative]: Kolasiński (2026),
    proof of 3.10, display (eq:structure:area) for non-negative ψ; from
    Hajłasz (2000), Theorem 12, p. 237, with p = n. *)
Theorem hsys_structure_area_nonnegative (psi : X -> R) :
  (forall x, A x -> 0 <= psi x) ->
  is_measure_measurable_function Leb (real_total_integrand (cut psi)) ->
  exists a : \bar R,
    is_measure_integral Leb (real_total_integrand (fun x => cut psi x * Ju x))
      a /\
    is_measure_integral HN
      (partial_function_total (fibre_nonnegative_sum u (cutE psi))) a.
Proof.
move=> hpsi hm.
have hg0 x : 0 <= cut psi x.
  rewrite /hsys_structure_cut; case: ifP => // /set_mem; exact: hpsi.
have [a [hL hH]] := hajlasz_theorem_12_area_nonnegative hf hFc hFm hFN hFL
  hg0 hm.
exists a; split; first by rewrite -hsys_structure_area_jacobian.
rewrite hsys_structure_area_integrand in hH.
rewrite -(@hsys_fibre_nonnegative_transfer R _ _ f u A) //.
  by move=> x hx; exact: (hfu (hsys_structure_A_ball hx)).1.
by move=> x hx; rewrite memNset.
Qed.

(** Source for [hsys_structure_area_summable]: Kolasiński (2026), proof
    of 3.10, display (eq:structure:area) for ψ with ψ |J u| summable;
    from Hajłasz (2000), Theorem 12, p. 237, with p = n. *)
Theorem hsys_structure_area_summable (psi : X -> R) :
  is_measure_measurable_function Leb (real_total_integrand (cut psi)) ->
  is_measure_summable Leb (real_total_integrand (fun x => cut psi x * Ju x)) ->
  exists a : R,
    is_measure_integral Leb (real_total_integrand (fun x => cut psi x * Ju x))
      a%:E /\
    is_measure_integral HN (fibre_numerical_integrand u (cutE psi)) a%:E.
Proof.
move=> hm hs.
rewrite -hsys_structure_area_jacobian in hs.
have [a [hL hH]] := hajlasz_theorem_12_area_summable hf hFc hFm hFN hFL hm hs.
exists a; split; first by rewrite -hsys_structure_area_jacobian.
rewrite hsys_structure_area_integrand in hH.
rewrite -(@hsys_fibre_numerical_transfer R _ _ f u A) //.
  by move=> x hx; exact: (hfu (hsys_structure_A_ball hx)).1.
by move=> x hx; rewrite memNset.
Qed.

End StructureArea.
