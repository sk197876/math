(** Federer (1969), 4.5.9, p. 482: "lambda, mu, F, G, S, C, E are
    uniquely determined by T (because f is L^n almost determined by
    T)".  If f and g satisfy the hypotheses of 4.5.9 with the same T,
    then E^n restricted (f - g) = 0 (4.1.7, p. 358), hence f = g L^n
    almost everywhere by 4.1.26, p. 383 (with W = R^n and c = 0), and
    the objects of the statement coincide by
    [subgraph_current_almost_determined].  The local summability of
    f - g, which Federer's hypothesis presupposes, is
    [subgraph_current_difference_density]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  FiniteExteriorPowers ExteriorGrading AlternatingForms AlternatingPairing
  PairingLinear MultivectorDualUP MultivectorDualSealed CurrentSpaces
  CurrentDensityUP CurrentDensityAction CurrentPointEvaluation
  CurrentSupportExtensionality EuclideanFundamentalCurrent
  TopDensityOpenAlmostConstancy MeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP SummableRealFunctionUP
  SummableRealArithmetic EuclideanLebesgueDimensions PartialFunctionUP
  NormalCurrentsUP NormalTopCoefficient SubgraphCurrentHead
  SubgraphCurrentAlmost SubgraphCurrentStatement SubgraphCurrentRegionBorel
  SubgraphCurrentBoundary SubgraphCurrentLocalSummable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCurrentDetermined.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (y : X) (_ : True) =>
  @norm_full_domain_interior R X NX y).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation DY := (@current_test_space R h2 n Full hFull n).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation CY := (@full_current_space R h2 n n).
Local Notation tvV := (@current_test_value R h2 n setT hV n).
Local Notation tvY := (@current_test_value R h2 n Full hFull n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).

(** Source for [subgraph_current_test_from_full]: a test form for the
    full domain R^n (4.3.1, p. 435) is a test form in D^n(R^n) of
    4.5.8, p. 481 (the two descriptions of the open set R^n differ
    only in the proof that it is open), as used in Federer 4.5.9,
    p. 482.  Supporting lemma. *)
Lemma subgraph_current_test_from_full (psi : DY) :
  exists phi : DT, forall y, tvV phi y = tvY psi y.
Proof.
have e : hFull = hV by exact: Prop_irrelevance.
pose P h := exists phi : @current_test_space R h2 n setT h n,
  forall y, @current_test_value R h2 n setT h n phi y = tvY psi y.
have hP : P hFull by exists psi.
by rewrite e in hP.
Qed.

(** Source for [subgraph_current_coefficient_pairing]: f_phi(y) =
    <e_1 ^ ... ^ e_n, phi(y)>, Federer 4.5.8, p. 482 (1.4.1, p. 17).
    Supporting lemma. *)
Lemma subgraph_current_coefficient_pairing (phi : DT) y :
  coef phi y = pairing top (tvV phi y).
Proof. by rewrite /normal_top_coefficient MultivectorDual.laws. Qed.

(** Source for [subgraph_current_difference_action]: if T = E^n
    restricted f = E^n restricted g, then E^n restricted (f - g) = 0,
    Federer 4.5.9, p. 482 (4.1.7, p. 358).  Supplied proof detail. *)
Lemma subgraph_current_difference_action (T : CB) (f g : X -> R) :
  subgraph_current_restriction T f -> subgraph_current_restriction T g ->
  @is_current_density_action R h2 n n Leb (fun x => (f x - g x) *: top)
    (0 : CY).
Proof.
move=> hTf hTg psi.
have [phi hphi] := subgraph_current_test_from_full psi.
have hI := real_total_integral_subtract hLeb (hTf phi) (hTg phi).
rewrite subrr in hI.
have -> : @current_value R h2 n Full hFull n (0 : CY) psi = 0.
  by rewrite -(scale0r (0 : CY)) current_value_scale mul0r.
apply: (measure_integral_graph_equivalent _ hI) => x y.
rewrite !real_total_integrand_graph.
rewrite -hphi !subgraph_current_coefficient_pairing.
have -> : pairing ((f x - g x) *: top) (tvV phi x) =
    (f x - g x) * pairing top (tvV phi x).
  by rewrite -(pairing_leftE (tvV phi x)) linearZ.
by rewrite mulrBl (mulrC (f x)) (mulrC (g x)).
Qed.

(** Source for [subgraph_current_function_determined]: "f is L^n almost
    determined by T", Federer 4.5.9, p. 482: if f and g satisfy the
    hypotheses with the same T, then f = g L^n almost everywhere, by
    4.1.26, p. 383, applied to E^n restricted (f - g) = 0 with W = R^n
    and c = 0.  Supplied proof detail. *)
Lemma subgraph_current_function_determined (T : CB) (f g : X -> R) :
  subgraph_current_hypotheses T f -> subgraph_current_hypotheses T g ->
  Leb (~` [set x | f x = g x]) = 0%E.
Proof.
move=> [hf hTf _] [hg hTg _].
have hfg (phi : DT) : exists a : R, is_measure_integral Leb
    (real_total_integrand (fun y => coef phi y * f y - coef phi y * g y))
    a%:E.
  have hh := real_total_integral_subtract hLeb (hTf phi) (hTg phi).
  by eexists; exact: hh.
have hField := @subgraph_current_difference_density R h2 n f g hf hg hfg.
have hAct := subgraph_current_difference_action hTf hTg.
have hSupp : @current_support R h2 n Full hFull n
    ((0 : CY) - 0 *: @euclidean_fundamental_current R h2 n) `<=` ~` setT.
  rewrite scale0r subr0 setCT.
  by apply/(@current_empty_support_iff_zero R h2 n n Full hFull).
have := top_density_open_almost_constant hField hAct openT hSupp.
rewrite /measure_almost_everywhere_on => h.
rewrite -h; congr (Leb _); apply/seteqP; split => x /=.
  by move=> hx; split=> //; apply/eqP; rewrite subr_eq0; exact/eqP.
by move=> [_ hx] he; apply: hx; rewrite /= he subrr.
Qed.

(** Source for [subgraph_current_boundary_region]: S = (-1)^n
    boundary(E^(n+1) restricted G) depends only on the set G, Federer
    4.5.9, p. 482.  Supporting lemma. *)
Lemma subgraph_current_boundary_region (f g : X -> R) :
  subgraph_current_region f = subgraph_current_region g ->
  subgraph_current_boundary h2 f = subgraph_current_boundary h2 g.
Proof.
move=> e; rewrite /subgraph_current_boundary /subgraph_current_region_current.
move: (subgraph_current_region_measurable f).1
  (subgraph_current_region_measurable g).1.
rewrite e => h1 h3.
by rewrite (Prop_irrelevance h1 h3).
Qed.

(** Source for [federer_4_5_9_function_determined]: "f is L^n almost
    determined by T", Federer 4.5.9, p. 482: two functions f and g
    satisfying the hypotheses of 4.5.9 with the same T agree L^n almost
    everywhere.  Direct formalisation. *)
Theorem federer_4_5_9_function_determined (T : CB) (f g : X -> R) :
  subgraph_current_hypotheses T f -> subgraph_current_hypotheses T g ->
  Leb (~` [set x | f x = g x]) = 0%E.
Proof. exact: subgraph_current_function_determined. Qed.

(** Source for [federer_4_5_9_determined]: "lambda, mu, F, G, S, C, E
    are uniquely determined by T (because f is L^n almost determined by
    T)", Federer 4.5.9, p. 482: if f and g satisfy the hypotheses with
    the same T, the seven objects coincide.  Direct formalisation. *)
Theorem federer_4_5_9_determined (T : CB) (f g : X -> R) :
  subgraph_current_hypotheses T f -> subgraph_current_hypotheses T g ->
  [/\ subgraph_current_lower f = subgraph_current_lower g,
    subgraph_current_upper f = subgraph_current_upper g,
    subgraph_current_mean f = subgraph_current_mean g,
    subgraph_current_region f = subgraph_current_region g &
    [/\ subgraph_current_boundary h2 f = subgraph_current_boundary h2 g,
      subgraph_current_core f = subgraph_current_core g &
      subgraph_current_jump f = subgraph_current_jump g]].
Proof.
move=> hf hg.
have [h1 h3 h4 h5 [h6 h7]] := subgraph_current_almost_determined
  (subgraph_current_function_determined hf hg).
split=> //; split=> //.
exact: subgraph_current_boundary_region.
Qed.

End SubgraphCurrentDetermined.
