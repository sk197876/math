(** Federer (1969), 5.2.5, p. 539, summation of the local
    energy estimates for the coordinate-word derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerMetric InnerNorm
  EuclideanLebesgueDimensions CoveringFamilyUP CurrentMapDifferential
  ContinuousMultilinearUP NormHigherDifferentialUP
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality ExtendedRealOrderTopology SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  SobolevHilbertDifferential EllipticIteratedHilbertSquares EllipticCoordinateWordDerivatives.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_square_local_energy]: squaring the
    local estimate for one word in Federer 5.2.5, p. 539,
    with the coefficient M/c times the inverse square of
    the difference of the radii. *)
Lemma elliptic_square_local_energy (R : realType) (c M d a p : R) :
  0 < c -> 0 <= M -> 0 < d -> 0 <= a -> 0 <= p ->
  Num.sqrt c * a <= Num.sqrt M * p / d ->
  a^+2 <= (M/c) * (d^-1)^+2 * p^+2.
Proof.
move=>hc hM hd ha hp hBound.
have hLeft := mulr_ge0 (sqrtr_ge0 c) ha.
have hRight := divr_ge0 (mulr_ge0 (sqrtr_ge0 M) hp) (ltW hd).
have h := lerXn2r 2%N hLeft hRight hBound.
have hSquareLeft : (Num.sqrt c * a)^+2 = c * a^+2.
  by rewrite exprMn (sqr_sqrtr (ltW hc)).
have hSquareRight : (Num.sqrt M * p / d)^+2 = M * p^+2 * (d^-1)^+2.
  by rewrite !exprMn (sqr_sqrtr hM).
rewrite hSquareLeft hSquareRight in h.
have hcInv : 0 <= c^-1 by rewrite invr_ge0; exact: ltW hc.
have hCancel := ler_wpM2l hcInv h.
have hEqLeft : c^-1 * (c * a^+2) = a^+2.
  by rewrite mulrA (mulVf (lt0r_neq0 hc)) mul1r.
have hEqRight : c^-1 * (M * p^+2 * (d^-1)^+2) =
    (M/c) * (d^-1)^+2 * p^+2 by ring.
by rewrite hEqLeft hEqRight in hCancel.
Qed.

(** Source for [elliptic_integral_word_square_sum]:
    the finite sum of coordinate-word energies in Federer
    5.2.5, p. 539, retains the normalization factor when
    integrated on the ball. The pointwise identity is
    needed only on the original domain of integration. *)
Lemma elliptic_integral_word_square_sum (R : realType)
    (X : choiceType) (I : finType) (mu : set X -> \bar R)
    (hm : is_measure mu) (A : set X)
    (f : I -> X -> R) (a : I -> R) (G : X -> R) (b c : R) :
  (forall i, is_measure_integral (measure_restrict mu A)
    (real_total_integrand (fun x => (f i x)^+2)) ((a i)^+2)%:E) ->
  is_measure_integral (measure_restrict mu A)
    (real_total_integrand (fun x => (G x)^+2)) (b^+2)%:E ->
  (forall x, A x -> (\sum_(i : I) (f i x)^+2) = c*(G x)^+2) ->
  (\sum_(i : I) (a i)^+2) = c*b^+2.
Proof.
move=>hTerms hG hPoint.
pose nu := measure_restrict mu A.
have hn := measure_restrict_is_measure hm A.
have hSum := @finite_signed_real_sum_integral R X I nu hn
  (index_enum I) (fun i x => (f i x)^+2) (fun i => (a i)^+2) (fun i _ => hTerms i).
have hScale := @real_total_integral_scale R X nu hn _ (b^+2) c hG.
have hEqual :
    measure_almost_equal nu
    (real_total_integrand (fun x => \sum_(i : I) (f i x)^+2))
    (real_total_integrand (fun x => c*(G x)^+2)).
  apply/restricted_almost_everywhere_iff.
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _ hx.
  exists (c*(G x)^+2)%:E.
  by rewrite !real_total_integrand_graph (hPoint x hx); split.
have hComp := @measure_integral_almost_equal R X nu hn _ _ _ hSum hEqual.
exact: EFin_inj (measure_integral_unique hComp hScale).
Qed.

Section CoordinateEnergy.
Variables (R : realType) (m n : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R n).
Local Notation hH := (@euclidean_hom_inner_productP R m n).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (Z : nat -> lmodType R)
  (ev : forall i, {ffun 'I_i -> X} -> Hom (Z i) Y) (ZN : forall i, Z i -> R).
Hypothesis hZ : forall i, is_continuous_multilinear_space NX NY (@ev i) (@ZN i).
Variables (A : set X) (f : X -> Y) (i : nat) (D : X -> Z i) (E : X -> Z i.+1).
Variables (b : T) (r rho c M : R).
Local Notation Br := (metric_open_ball b r).
Local Notation BR := (metric_open_ball b rho).
Local Notation Wr := (measure_restrict L Br).
Local Notation WR := (measure_restrict L BR).
Local Notation W := ({ffun 'I_i -> 'I_m}).
Local Notation word_value s := (fun x => @ev i [ffun j => e (s j)] (D x)).
Local Notation word_gradient s := (@current_map_differential R m n A (word_value s)).

(** Source for [elliptic_coordinate_energy_summed_transition]:
    Federer 5.2.5, p. 539, the inequality
    (i+1)! |D^(i+1)f|_{b,r}^2 <= (M/c)(rho-r)^(-2)
    i! |D^i f|_{b,rho}^2. The scalar integrals are those
    of the actual derivative squares, in the finite case used
    in the proof. The final premise is 5.2.3 for each
    coordinate-word field. *)
Theorem elliptic_coordinate_energy_summed_transition
    (a p : W -> R) (high low : R) :
  0 < c -> 0 <= M -> r < rho -> Br `<=` A -> BR `<=` A ->
  (forall x, A x -> has_norm_higher_differential NX ev ZN A f i x (D x)) ->
  (forall x, A x -> has_norm_higher_differential NX ev ZN A f i.+1 x (E x)) ->
  (forall s, 0 <= a s) -> (forall s, 0 <= p s) ->
  (forall s : W, is_measure_integral Wr
    (real_total_integrand (fun x => (NH (word_gradient s x))^+2)) ((a s)^+2)%:E) ->
  (forall s : W, is_measure_integral WR
    (real_total_integrand (fun x => (NY (word_value s x))^+2)) ((p s)^+2)%:E) ->
  is_measure_integral Wr
    (real_total_integrand (fun x => (sobolev_hilbert_differential_length hY e (@ev i.+1)
      (E x))^+2)) (high^+2)%:E ->
  is_measure_integral WR
    (real_total_integrand (fun x => (sobolev_hilbert_differential_length hY e (@ev i)
      (D x))^+2)) (low^+2)%:E ->
  (forall s, Num.sqrt c * a s <= Num.sqrt M * p s / (rho-r)) ->
  i.+1`!%:R * high^+2 <= (M/c) * ((rho-r)^-1)^+2 * (i`!%:R * low^+2).
Proof.
move=>hc hM hGap hBr hBR hD hE ha hp hSmall hLarge hHi hLo hBound.
have hm := euclidean_lebesgue_is_measure R m.
have hHigh := @elliptic_integral_word_square_sum R T W L hm Br
  (fun s x => NH (word_gradient s x)) a
  (fun x => sobolev_hilbert_differential_length hY e (@ev i.+1) (E x))
  high (i.+1`!%:R) hSmall hHi.
have hHighPoint (x : T) (hx : Br x) :
    (\sum_(s : W) (NH (word_gradient s x))^+2) =
      i.+1`!%:R * (sobolev_hilbert_differential_length hY e (@ev i.+1) (E x))^+2.
  exact: (@elliptic_coordinate_word_gradient_squares R m n Z ev ZN hZ A f i D
    x (E x) hD (hE x (hBr x hx))).
have hHighSum := hHigh hHighPoint.
have hLow := @elliptic_integral_word_square_sum R T W L hm BR
  (fun s x => NY (word_value s x)) p
  (fun x => sobolev_hilbert_differential_length hY e (@ev i) (D x))
  low (i`!%:R) hLarge hLo.
have hLowPoint (x : T) (_ : BR x) :
    (\sum_(s : W) (NY (word_value s x))^+2) =
      i`!%:R * (sobolev_hilbert_differential_length hY e (@ev i) (D x))^+2.
  exact: esym (elliptic_hilbert_differential_length_factorial_square hY e (@ev i) (D x)).
have hLowSum := hLow hLowPoint.
have hd : 0 < rho-r by rewrite subr_gt0.
rewrite -hHighSum -hLowSum mulr_sumr.
apply: ler_sum=> s _.
exact: (@elliptic_square_local_energy R c M (rho-r) (a s) (p s)
  hc hM hd (ha s) (hp s) (hBound s)).
Qed.
End CoordinateEnergy.
