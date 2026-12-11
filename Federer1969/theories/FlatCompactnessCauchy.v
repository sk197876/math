(** Federer (1969), 4.2.17, p. 415: "Therefore Psi_1 and Psi_2 are
    totally bounded relative to F_K and script-F_K, respectively.  For
    each member T of the set in (1) we apply 4.2.9 and infer P in Phi_1,
    f_# P in Psi_1, T = f_# T = f_# P + f_# Q + df_# S,
      F_K(T - f_# P) <= M(f_# Q) + M(f_# S)
        <= [Lip(f)^m + Lip(f)^(m+1)] 2n^(2m+2) c eps.
    Similarly we treat (2) by using Phi_2, Psi_2 and script-F_K."
    Formal reading.  Total boundedness is used in the form required by
    [metric_ultrafilter_cauchy_compact] (FlatCompactnessFilters.v): every
    ultrafilter containing the set of 4.2.17(1), respectively (2),
    contains a ball of each radius e > 0.  For given e the retraction g
    of FlatCompactnessRetraction.v, with Lipschitz constant L and tube
    radius delta, is fixed, and eps is chosen with 0 < eps <= 1,
    2 n eps <= delta and 4 [L^m + L^(m+1)] gamma eps c < e, where
    gamma = 2 n^(2m+2).  The deformation data of
    FlatCompactnessDeformation.v attach to each T the coefficients a_j of
    P = sum_j a_j Y_j; they are bounded, hence converge along the
    ultrafilter.  If the coefficients of T and T0 differ by less than eta,
    then
      T - T0 = g_#(P - P0) + (g_# Q - g_# Q0) + d(g_# S - g_# S0),
    all supports lie in K, and the masses of the two currents sum to less
    than e; for integral currents both are rectifiable with support in K
    (4.1.24, p. 380, and 4.1.29, p. 386).  The members of the ultrafilter
    with nearly equal coefficients replace the finite sets Psi_i. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassFiniteSumBound
  CurrentFiniteMassHomogeneity CurrentVariationSubadditive
  CurrentSupportLinearUnion CurrentFlatMassComparison
  CurrentLocallyFlatBoundary NormalCurrentsUP NormalCurrentLinear
  FlatCurrentsUP FlatCurrentUnion FlatCurrentSpaces
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableNeighbourhoodRetract AdditiveSubgroupRepresentationUP
  IntegralCurrentGroupSpaces IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatCurrentMetric EuclideanClosedSupportTube
  LipschitzNeighbourhoodRetractUP NormalMassPolyhedralInfimum
  DeformationTheoremStatement FlatCompactnessFilters
  FlatCompactnessStatement FlatCompactnessRetraction
  FlatCompactnessDeformation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessCauchy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Flat p T := (@is_flat_current R h2 n p Full hFull T).
Local Notation Rectifiable p T :=
  (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation Normal p K T :=
  (@normal_currents_supported_in R h2 n Full hFull p K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation LocLip f := (@is_locally_metric_lipschitz R XT XT Full f).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gamma := (@deformation_theorem_constant R n).
Local Notation mreal p T := (@normal_current_mass_real R h2 n hFull p T).
Local Notation push hL T := (@flat_compactness_push R h2 n _ hL _ T).
Local Notation FM p K := (real_norm_metric_space
  (@flat_current_norm_is_norm R h2 n p Full hFull K)).
Local Notation incF p K := (@flat_current_inclusion R h2 n p Full hFull K).
Local Notation IM p K := (@integral_flat_current_metric R h2 n p Full hFull K).
Local Notation incI p K :=
  (@integral_flat_current_inclusion R h2 n p Full hFull K).

(** Source for [flat_compactness_half_pos]: Federer 4.2.17, p. 415:
    supporting arithmetic, 0 < x implies 0 < x / 2. *)
Lemma flat_compactness_half_pos (x : R) : 0 < x -> 0 < x / 2.
Proof. move=> hx; lra. Qed.

(** Source for [flat_compactness_two_n_ge0]: Federer 4.2.17, p. 415,
    "{x: dist(x,K) <= 2n eps}": supporting arithmetic, 0 <= 2 n. *)
Lemma flat_compactness_two_n_ge0 : (0 : R) <= 2 * n%:R.
Proof.
apply: mulr_ge0; [lra | exact: ler0n].
Qed.

(** Source for [flat_compactness_small_eps]: Federer 4.2.17, p. 415,
    "Whenever 0 < eps < 1 with {x: dist(x,K) <= 2n eps} c dmn f" and
    "[Lip(f)^m + Lip(f)^(m+1)] 2n^(2m+2) c eps": supporting arithmetic;
    eps may be chosen with 0 < eps <= 1, k eps <= d and
    4 (a g eps c + b g eps c) < e. *)
Lemma flat_compactness_small_eps (k d a b g c e : R) :
  0 <= k -> 0 < d -> 0 <= a -> 0 <= b -> 0 <= g -> 0 <= c -> 0 < e ->
  exists eps : R, [/\ 0 < eps, eps <= 1, k * eps <= d &
    4 * (a * (g * (eps * c)) + b * (g * (eps * c))) < e].
Proof.
move=> hk hd ha hb hg hc he.
pose Z := 4 * ((a + b) * (g * c)).
have h4 : (0 : R) <= 4 by lra.
have hZ : 0 <= Z.
  exact: (mulr_ge0 h4 (mulr_ge0 (addr_ge0 ha hb) (mulr_ge0 hg hc))).
have hk1 : 0 < k + 1 := ltr_wpDl hk ltr01.
have hZ1 : 0 < Z + 1 := ltr_wpDl hZ ltr01.
have hd' : 0 < d / (k + 1) := divr_gt0 hd hk1.
have he' : 0 < e / (Z + 1) := divr_gt0 he hZ1.
pose eps := Num.min 1 (Num.min (d / (k + 1)) (e / (Z + 1))).
have h0 : 0 < eps by rewrite /eps !lt_min ltr01 hd' he'.
have h1 : eps <= 1 by rewrite /eps ge_min lexx.
have hd2 : eps <= d / (k + 1) by rewrite /eps !ge_min lexx /= orbT.
have he2 : eps <= e / (Z + 1) by rewrite /eps !ge_min lexx /= !orbT.
exists eps; split=> //.
  apply: le_trans (ler_wpM2l hk hd2) _.
  by rewrite mulrA ler_pdivrMr // mulrDr mulr1 (mulrC k d) lerDl ltW.
have -> : 4 * (a * (g * (eps * c)) + b * (g * (eps * c))) = Z * eps.
  by rewrite /Z -mulrDl [eps * c]mulrC !mulrA.
apply: le_lt_trans (ler_wpM2l hZ he2) _.
by rewrite mulrA ltr_pdivrMr // mulrDr mulr1 (mulrC Z e) ltrDl.
Qed.

(** Source for [flat_compactness_eta]: Federer 4.2.17, p. 415, "Psi_1 is
    N and F_K compact": supporting arithmetic; for l > 0, y >= 0 and
    e > 0 there is eta > 0 with l (eta y) <= e / 2. *)
Lemma flat_compactness_eta (l y e : R) : 0 < l -> 0 <= y -> 0 < e ->
  exists eta : R, 0 < eta /\ l * (eta * y) <= e / 2.
Proof.
move=> hl hy he.
have hW : 0 < l * (y + 1) := mulr_gt0 hl (ltr_wpDl hy ltr01).
have he2 : 0 < e / 2 := flat_compactness_half_pos he.
have heta : 0 < e / 2 / (l * (y + 1)) := divr_gt0 he2 hW.
exists (e / 2 / (l * (y + 1))); split=> //.
have hy1 : y <= y + 1 by rewrite lerDl ler01.
have := ler_wpM2l (ltW heta) (ler_wpM2l (ltW hl) hy1).
by rewrite divfK ?gt_eqF // mulrCA.
Qed.

(** Source for [flat_compactness_sum_bound]: Federer 4.2.17, p. 415,
    "F_K(T - f_# P) <= M(f_# Q) + M(f_# S) <= [Lip(f)^m + Lip(f)^(m+1)]
    2n^(2m+2) c eps": supporting arithmetic for the total error. *)
Lemma flat_compactness_sum_bound (u v w e : R) :
  u <= e / 2 -> 4 * (v + w) < e -> u + (v + v) + (w + w) < e.
Proof. move=> hu hvw; lra. Qed.

(** Source for [flat_compactness_close]: Federer 4.2.17, p. 415,
    "Psi_1 ... totally bounded": supporting arithmetic; two numbers
    within eta / 2 of p are within eta of each other. *)
Lemma flat_compactness_close (x y p eta : R) :
  `|x - p| < eta / 2 -> `|y - p| < eta / 2 -> `|x - y| < eta.
Proof.
move=> hx hy.
have -> : x - y = (x - p) - (y - p) by rewrite opprB addrA subrK.
apply: le_lt_trans (ler_normB _ _) _.
lra.
Qed.

(** Source for [flat_compactness_subDD]: Federer 4.2.17, p. 415,
    "T = f_# T = f_# P + f_# Q + df_# S": supporting group identity
    (x + y) - (x0 + y0) = (x - x0) + (y - y0). *)
Lemma flat_compactness_subDD (V : zmodType) (x y x0 y0 : V) :
  x + y - (x0 + y0) = x - x0 + (y - y0).
Proof. by rewrite opprD addrACA. Qed.

(** Source for [flat_compactness_choice]: Federer 4.2.17, p. 415, "For
    each member T of the set in (1) we apply 4.2.9 and infer P in
    Phi_1": supporting lemma; the data of 4.2.9 are chosen for every
    member at once. *)
Lemma flat_compactness_choice (A B : Type) (P : A -> Prop)
    (Q : A -> B -> Prop) (b0 : B) :
  (forall x, P x -> exists y, Q x y) ->
  exists g : A -> B, forall x, P x -> Q x (g x).
Proof.
move=> h.
exists (fun x => match pselect (P x) with
  | left hx => proj1_sig (cid (h x hx))
  | right _ => b0
  end).
move=> x hx /=; case: pselect=> [hx'|//].
exact: (proj2_sig (cid (h x hx'))).
Qed.

(** Source for [flat_compactness_inclusion_sub]: Federer 4.1.12, p. 368:
    the inclusion of F_(m,K)(R^n) in the currents is linear. *)
Lemma flat_compactness_inclusion_sub m (K : Index) (z w : FM m K) :
  incF m K (z - w) = incF m K z - incF m K w.
Proof. by rewrite -[LHS]hom_as_linearE linearB !hom_as_linearE. Qed.

(** Source for [flat_compactness_support_add]: Federer 4.1.7, p. 358,
    spt (T + S) c spt T u spt S (4.1.9, p. 363). *)
Lemma flat_compactness_support_add p (T S : C p) (E : set X) :
  spt p T `<=` E -> spt p S `<=` E -> spt p (T + S) `<=` E.
Proof.
move=> hT hS x; rewrite -[T]scale1r.
by case/current_support_linear_union=> hx; [exact: hT | exact: hS].
Qed.

(** Source for [flat_compactness_support_sub]: Federer 4.1.7, p. 358,
    spt (T - S) c spt T u spt S (4.1.9, p. 363). *)
Lemma flat_compactness_support_sub p (T S : C p) (E : set X) :
  spt p T `<=` E -> spt p S `<=` E -> spt p (T - S) `<=` E.
Proof.
move=> hT hS x; rewrite addrC -scaleN1r.
by case/current_support_linear_union=> hx; [exact: hS | exact: hT].
Qed.

(** Source for [flat_compactness_mass_sub]: Federer 4.1.7, p. 358, M is
    a seminorm: M(T - S) <= M(T) + M(S) if M(S) < oo. *)
Lemma flat_compactness_mass_sub p (T S : C p) : (M p S < +oo)%E ->
  (M p (T - S) <= M p T + M p S)%E.
Proof.
move=> hS.
apply: le_trans (current_mass_subadditive T (- S)) _.
rewrite -scaleN1r current_finite_mass_homogeneous // normrN1 mul1e.
exact: lexx.
Qed.

(** Source for [flat_compactness_normal_sub]: Federer 4.1.7, p. 358:
    N_m(R^n) is a vector space. *)
Lemma flat_compactness_normal_sub p (T S : C p) :
  normal p T -> normal p S -> normal p (T - S).
Proof.
move=> hT hS.
have h := @normal_current_linear R h2 n Full hFull p (-1) S T hS hT.
by rewrite scaleN1r addrC in h.
Qed.

(** Source for [flat_compactness_combination_mass]: Federer 4.2.17,
    p. 415, "Phi_1 is N compact": if |a_j - a0_j| < eta for all j, then
    M(sum_j a_j Y_j - sum_j a0_j Y_j) <= eta sum_j M(Y_j) (4.1.7,
    p. 358). *)
Lemma flat_compactness_combination_mass m q (Yc : 'I_q -> C m)
    (a a0 y : 'I_q -> R) (eta : R) :
  (forall j, M m (Yc j) = (y j)%:E) -> (forall j, 0 <= y j) ->
  (forall j, `|a j - a0 j| < eta) ->
  (M m (\sum_j a j *: Yc j - \sum_j a0 j *: Yc j) <=
    (eta * \sum_j y j)%:E)%E.
Proof.
move=> hy hy0 ha.
have -> : \sum_j a j *: Yc j - \sum_j a0 j *: Yc j =
    \sum_j (a j - a0 j) *: Yc j.
  by rewrite -sumrB; apply: eq_bigr=> j _; rewrite scalerBl.
rewrite mulr_sumr.
apply: current_mass_finite_sum_bound=> j /=.
rewrite current_finite_mass_homogeneous; last by rewrite hy ltry.
rewrite hy -EFinM lee_fin.
exact: (ler_wpM2r (hy0 j) (ltW (ha j))).
Qed.

(** Source for [flat_compactness_integral_rectifiable]: Federer 4.1.24,
    p. 381: I_m(R^n) c R_m(R^n). *)
Lemma flat_compactness_integral_rectifiable p (T : C p) :
  integral p T -> Rectifiable p T.
Proof.
case: p T=> [|j] T [J hJ]; exists J; first exact: hJ.
exact: hJ.1.
Qed.

(** Source for [flat_compactness_push_support_in]: Federer 4.2.17,
    p. 415, "f retracting some bounded neighborhood of K in R^n onto K":
    spt f_# T c f(spt T) c K when spt T lies in the tube mapped into K
    (4.1.14, p. 371). *)
Lemma flat_compactness_push_support_in (f : X -> X) (hL : LocLip f)
    (K : Index) (r : R) p (T : C p) :
  (forall x, tube (smooth_compact_carrier K) r x ->
    smooth_compact_carrier K (f x)) ->
  Flat p T -> spt p T `<=` tube (smooth_compact_carrier K) r ->
  spt p (push hL T) `<=` smooth_compact_carrier K.
Proof.
move=> hf hT hS x hx.
have [y hy <-] := @flat_compactness_push_support R h2 n f hL p T hT x hx.
exact: hf y (hS y hy).
Qed.

(** Source for [flat_compactness_push_mass_le]: Federer 4.2.17, p. 415,
    "M(f_# Q) + M(f_# S) <= [Lip(f)^m + Lip(f)^(m+1)] ...": the bound
    M(f_# T) <= L^p M(T) of 4.1.14, p. 371, with M(T) <= b. *)
Lemma flat_compactness_push_mass_le (f : X -> X) (hL : LocLip f) p
    (T : C p) (L b : R) :
  normal p T -> 0 <= L -> @is_metric_lipschitz_bound R XT XT setT f L ->
  (M p T <= b%:E)%E -> (M p (push hL T) <= (L ^+ p * b)%:E)%E.
Proof.
move=> hT hL0 hLip hb.
have [hF hfin] := normal_current_is_flat_finite_mass hT.
apply: le_trans
  (@flat_compactness_push_mass R h2 n f hL p T L hF hfin hLip) _.
have [eT _] := mreal p T hT.
rewrite eT -EFinM lee_fin.
apply: ler_wpM2l; first exact: (exprn_ge0 p hL0).
by rewrite -lee_fin -eT.
Qed.

(** Source for [flat_compactness_push_decomposition]: Federer 4.2.17,
    p. 415, "T = f_# T = f_# P + f_# Q + df_# S", for T in N_(m,K)(R^n)
    and a retraction f which is the identity on K (4.1.14, p. 371). *)
Lemma flat_compactness_push_decomposition (f : X -> X) (hL : LocLip f)
    (K : Index) m (T P Q : C m) (S : C m.+1) :
  (forall x, smooth_compact_carrier K x -> f x = x) ->
  Normal m K T -> T = P + Q + bd m S ->
  normal m P -> normal m Q -> normal m.+1 S ->
  T = push hL P + push hL Q + bd m (push hL S).
Proof.
move=> hFix [hTN hTK] eT hP hQ hS.
have hTF := (normal_current_is_flat_finite_mass hTN).1.
have hPF := (normal_current_is_flat_finite_mass hP).1.
have hQF := (normal_current_is_flat_finite_mass hQ).1.
have hSF := (normal_current_is_flat_finite_mass hS).1.
have hBF : Flat m (bd m S) := flat_current_boundary hSF.
have hPQF : Flat m (P + Q).
  have h := flat_current_linear_combination 1 hPF hQF.
  by rewrite scale1r in h.
have hT := @flat_compactness_push_fixed R h2 n f hL m T hTF
  (fun x hx => hFix x (hTK x hx)).
rewrite -{1}hT {1}eT.
rewrite (@flat_compactness_push_add R h2 n f hL m (P + Q) (bd m S) hPQF
  hBF).
rewrite (@flat_compactness_push_add R h2 n f hL m P Q hPF hQF).
by rewrite (@flat_compactness_push_boundary R h2 n f hL m S hSF).
Qed.

(** Source for [flat_compactness_rect_sub]: Federer 4.1.24, p. 380:
    R_(m,K)(R^n) is a group. *)
Lemma flat_compactness_rect_sub p (K : Index) (T S : C p) :
  Rect p K T -> Rect p K S -> Rect p K (T - S).
Proof.
move=> hT hS; apply: rectifiable_current_add=> //.
exact: rectifiable_current_negate.
Qed.

(** Source for [flat_compactness_push_rect]: Federer 4.2.17, p. 415,
    "Similarly we treat (2)": for integral T with support in the tube
    mapped into K, f_# T belongs to R_(m,K)(R^n) (4.1.24, p. 380, and
    4.1.29, p. 386). *)
Lemma flat_compactness_push_rect (f : X -> X) (hL : LocLip f)
    (K : Index) (r : R) p (T : C p) : Retract K ->
  (forall x, tube (smooth_compact_carrier K) r x ->
    smooth_compact_carrier K (f x)) ->
  normal p T -> integral p T ->
  spt p T `<=` tube (smooth_compact_carrier K) r ->
  Rect p K (push hL T).
Proof.
move=> hR hf hN hI hS.
apply: (proj2 (@rectifiable_neighbourhood_retract_index R h2 n Full hFull K
  hR p (push hL T))).
split.
  exact: (@flat_compactness_push_rectifiable R h2 n f hL p T
    (flat_compactness_integral_rectifiable hI)).
exact: (@flat_compactness_push_support_in f hL K r p T hf
  (normal_current_is_flat_finite_mass hN).1 hS).
Qed.

(** Source for [flat_compactness_coefficients]: Federer 4.2.17, p. 415,
    "For each member T of the set in (1) we apply 4.2.9 and infer
    P in Phi_1, f_# P in Psi_1, T = f_# T = f_# P + f_# Q + df_# S,
    F_K(T - f_# P) <= M(f_# Q) + M(f_# S) <= [Lip(f)^m + Lip(f)^(m+1)]
    2n^(2m+2) c eps": for e > 0 there are bounded coefficient maps
    coef and eta > 0 such that members T, T0 of the set in (1) whose
    coefficients differ by less than eta satisfy T - T0 = A + dS with
    A, S supported in K, M(A) + M(S) < e, and A, S rectifiable if T,
    T0 are integral. *)
Lemma flat_compactness_coefficients m (K : Index) (c e : R) :
  Retract K -> 0 <= c -> 0 < e ->
  exists q (coef : C m -> 'I_q -> R) (B eta : R), [/\ 0 < eta,
    (forall T, Normal m K T -> (N m T <= c%:E)%E ->
      forall j, `|coef T j| <= B) &
    forall T T0, Normal m K T -> (N m T <= c%:E)%E ->
      Normal m K T0 -> (N m T0 <= c%:E)%E ->
      (forall j, `|coef T j - coef T0 j| < eta) ->
      exists (A : C m) (S : C m.+1), [/\ T - T0 = A + bd m S,
        spt m A `<=` smooth_compact_carrier K,
        spt m.+1 S `<=` smooth_compact_carrier K,
        (M m A + M m.+1 S < e%:E)%E &
        (Integral m K T -> Integral m K T0 ->
          Rect m K A /\ Rect m.+1 K S)]].
Proof.
move=> hR hc he.
have [f [L [delta [hL hdelta hLip hFix hTube]]]] :=
  flat_compactness_retraction_exists hR.
have hLoc : LocLip f :=
  metric_lipschitz_is_local (metric_lipschitz_of_bound hLip).
have hL0 := ltW hL.
have hLm : 0 < L ^+ m := exprn_gt0 m hL.
have hLm1 : 0 <= L ^+ m.+1 := exprn_ge0 m.+1 hL0.
have hg : 0 <= gamma m := @flat_compactness_constant_ge0 R n m.
have [eps [heps heps1 hepsd hepsZ]] :=
  flat_compactness_small_eps flat_compactness_two_n_ge0 hdelta (ltW hLm)
    hLm1 hg hc he.
have [q [Yc [B [hYN hdata]]]] :=
  @flat_compactness_deformation_data R h2 n m K c eps heps heps1.
have [coef hcoef] := flat_compactness_choice (fun _ : 'I_q => 0)
  (fun T (hT : Normal m K T /\ (N m T <= c%:E)%E) => hdata T hT.1 hT.2).
pose y j := fine (M m (Yc j)).
have ey j : M m (Yc j) = (y j)%:E := (mreal m (Yc j) (hYN j)).1.
have hy0 j : 0 <= y j := (mreal m (Yc j) (hYN j)).2.
have hY : 0 <= \sum_j y j by apply: sumr_ge0=> j _; exact: hy0.
have [eta [heta hetaY]] := flat_compactness_eta hLm hY he.
have hTube' : tube (smooth_compact_carrier K) (2 * n%:R * eps) `<=`
    tube (smooth_compact_carrier K) delta :=
  euclidean_closed_support_tube_mono (fun x hx => hx) hepsd.
have hf : forall x, tube (smooth_compact_carrier K) (2 * n%:R * eps) x ->
    smooth_compact_carrier K (f x) := fun x hx => hTube x (hTube' x hx).
exists q, coef, B, eta; split=> //.
  move=> T hT hNT j.
  have [Q [S [_ hab _ _ _]]] := hcoef T (conj hT hNT).
  exact: hab j.
move=> T T0 hT hNT hT0 hNT0 hclose.
pose P := \sum_j coef T j *: Yc j.
pose P0 := \sum_j coef T0 j *: Yc j.
have [Q [S [eT _ [[hPN hQN hSN] [hPs hQs hSs]] [hMQ hMS] hint]]] :=
  hcoef T (conj hT hNT).
have [Q0 [S0 [eT0 _ [[hPN0 hQN0 hSN0] [hPs0 hQs0 hSs0]] [hMQ0 hMS0]
  hint0]]] := hcoef T0 (conj hT0 hNT0).
have hPF : Flat m P := (normal_current_is_flat_finite_mass hPN).1.
have hP0F : Flat m P0 := (normal_current_is_flat_finite_mass hPN0).1.
have hQF := (normal_current_is_flat_finite_mass hQN).1.
have hQ0F := (normal_current_is_flat_finite_mass hQN0).1.
have hSF := (normal_current_is_flat_finite_mass hSN).1.
have hS0F := (normal_current_is_flat_finite_mass hSN0).1.
have hDN : normal m (P - P0) := flat_compactness_normal_sub hPN hPN0.
have hDF : Flat m (P - P0) := (normal_current_is_flat_finite_mass hDN).1.
have eTp := @flat_compactness_push_decomposition f hLoc K m T P Q S hFix hT
  eT hPN hQN hSN.
have eT0p := @flat_compactness_push_decomposition f hLoc K m T0 P0 Q0 S0
  hFix hT0 eT0 hPN0 hQN0 hSN0.
have eA : T - T0 = push hLoc (P - P0) + (push hLoc Q - push hLoc Q0) +
    bd m (push hLoc S - push hLoc S0).
  rewrite {1}eTp {1}eT0p flat_compactness_subDD flat_compactness_subDD.
  rewrite (@flat_compactness_push_sub R h2 n f hLoc m P P0 hPF hP0F).
  by rewrite linearB.
have hsA : spt m (push hLoc (P - P0) + (push hLoc Q - push hLoc Q0))
    `<=` smooth_compact_carrier K.
  apply: (flat_compactness_support_add
    (@flat_compactness_push_support_in f hLoc K _ m (P - P0) hf hDF
      (flat_compactness_support_sub hPs hPs0))).
  exact: (flat_compactness_support_sub
    (@flat_compactness_push_support_in f hLoc K _ m Q hf hQF hQs)
    (@flat_compactness_push_support_in f hLoc K _ m Q0 hf hQ0F hQs0)).
have hsS : spt m.+1 (push hLoc S - push hLoc S0)
    `<=` smooth_compact_carrier K.
  exact: (flat_compactness_support_sub
    (@flat_compactness_push_support_in f hLoc K _ m.+1 S hf hSF hSs)
    (@flat_compactness_push_support_in f hLoc K _ m.+1 S0 hf hS0F hSs0)).
have hMD : (M m (P - P0) <= (eta * \sum_j y j)%:E)%E :=
  flat_compactness_combination_mass ey hy0 hclose.
have hMDp := @flat_compactness_push_mass_le f hLoc m (P - P0) L _ hDN hL0
  hLip hMD.
have hMQp := @flat_compactness_push_mass_le f hLoc m Q L _ hQN hL0 hLip hMQ.
have hMQ0p := @flat_compactness_push_mass_le f hLoc m Q0 L _ hQN0 hL0 hLip
  hMQ0.
have hMSp := @flat_compactness_push_mass_le f hLoc m.+1 S L _ hSN hL0 hLip
  hMS.
have hMS0p := @flat_compactness_push_mass_le f hLoc m.+1 S0 L _ hSN0 hL0
  hLip hMS0.
have hMA : (M m (push hLoc (P - P0) + (push hLoc Q - push hLoc Q0)) <=
    (L ^+ m * (eta * \sum_j y j) + (L ^+ m * (gamma m * (eps * c)) +
      L ^+ m * (gamma m * (eps * c))))%:E)%E.
  apply: le_trans (current_mass_subadditive _ _) _.
  rewrite EFinD; apply: leeD; first exact: hMDp.
  apply: le_trans
    (flat_compactness_mass_sub _ (le_lt_trans hMQ0p (ltry _))) _.
  by rewrite EFinD; exact: (leeD hMQp hMQ0p).
have hMS' : (M m.+1 (push hLoc S - push hLoc S0) <=
    (L ^+ m.+1 * (gamma m * (eps * c)) +
      L ^+ m.+1 * (gamma m * (eps * c)))%:E)%E.
  apply: le_trans
    (flat_compactness_mass_sub _ (le_lt_trans hMS0p (ltry _))) _.
  by rewrite EFinD; exact: (leeD hMSp hMS0p).
have hTot : (M m (push hLoc (P - P0) + (push hLoc Q - push hLoc Q0)) +
    M m.+1 (push hLoc S - push hLoc S0) < e%:E)%E.
  apply: le_lt_trans (leeD hMA hMS') _.
  rewrite -EFinD lte_fin.
  exact: (flat_compactness_sum_bound hetaY hepsZ).
exists (push hLoc (P - P0) + (push hLoc Q - push hLoc Q0)),
  (push hLoc S - push hLoc S0).
split=> // hTI hT0I.
have [hPI hQI hSI] := hint hTI.
have [hPI0 hQI0 hSI0] := hint0 hT0I.
have rP := @flat_compactness_push_rect f hLoc K _ m P hR hf hPN hPI hPs.
have rP0 := @flat_compactness_push_rect f hLoc K _ m P0 hR hf hPN0 hPI0
  hPs0.
have rQ := @flat_compactness_push_rect f hLoc K _ m Q hR hf hQN hQI hQs.
have rQ0 := @flat_compactness_push_rect f hLoc K _ m Q0 hR hf hQN0 hQI0
  hQs0.
have rS := @flat_compactness_push_rect f hLoc K _ m.+1 S hR hf hSN hSI hSs.
have rS0 := @flat_compactness_push_rect f hLoc K _ m.+1 S0 hR hf hSN0 hSI0
  hSs0.
split; last exact: (flat_compactness_rect_sub rS rS0).
rewrite (@flat_compactness_push_sub R h2 n f hLoc m P P0 hPF hP0F).
exact: (rectifiable_current_add (flat_compactness_rect_sub rP rP0)
  (flat_compactness_rect_sub rQ rQ0)).
Qed.

(** Source for [flat_compactness_normal_cauchy]: Federer 4.2.17, p. 415,
    "Therefore Psi_1 and Psi_2 are totally bounded relative to F_K ...
    F_K(T - f_# P) <= M(f_# Q) + M(f_# S)": every ultrafilter containing
    N_(m,K)(R^n) n {T: N(T) <= c} contains an F_K ball of each radius
    e > 0. *)
Lemma flat_compactness_normal_cauchy m (K : Index) (c : R) :
  Retract K -> 0 <= c ->
  forall F : set_system (FM m K), UltraFilter F ->
    F (@flat_compactness_normal_set R h2 n m K c) ->
  forall e : R, 0 < e -> exists x : FM m K, F (ball x e).
Proof.
move=> hR hc F hU hFA e he.
have hP : ProperFilter F := @ultra_proper _ F hU.
have [q [coef [B [eta [heta hB hcl]]]]] :=
  @flat_compactness_coefficients m K c e hR hc he.
have hBF : F [set z : FM m K | forall j, `|coef (incF m K z) j| <= B].
  by apply: filterS hFA=> z [hzN hzc]; exact: (hB _ hzN hzc).
have [p hp] := @ultrafilter_finite_bounded_limit R (FM m K) q F
  (fun z => coef (incF m K z)) B hU hBF.
have hG := @filterI _ F (@filter_filter _ F hP) _ _ hFA
  (hp _ (flat_compactness_half_pos heta)).
have [z0 [[hz0N hz0c] hz0p]] := @filter_ex _ F hP _ hG.
exists z0; apply: filterS hG=> z [[hzN hzc] hzp].
have hclose : forall j,
    `|coef (incF m K z0) j - coef (incF m K z) j| < eta.
  by move=> j; exact: (flat_compactness_close (hz0p j) (hzp j)).
have [A [S [eD hA hS hM _]]] := hcl _ _ hz0N hz0c hzN hzc hclose.
have hspt : spt m (incF m K z0 - incF m K z) `<=`
    smooth_compact_carrier K :=
  flat_compactness_support_sub hz0N.2 hzN.2.
rewrite ballEmdist /= real_norm_metric_distanceE -lte_fin.
rewrite -(@flat_current_norm_value R h2 n m Full hFull K (z0 - z)).
rewrite (flat_compactness_inclusion_sub z0 z).
apply: le_lt_trans (current_flat_decomposition_lower_bound hspt hS) _.
by rewrite eD addrK.
Qed.

(** Source for [flat_compactness_integral_cauchy]: Federer 4.2.17,
    p. 415, "Similarly we treat (2) by using Phi_2, Psi_2 and
    script-F_K": every ultrafilter containing
    I_(m,K)(R^n) n {T: N(T) <= c} contains a script-F_K ball of each
    radius e > 0 (4.1.24, p. 382). *)
Lemma flat_compactness_integral_cauchy m (K : Index) (c : R) :
  Retract K -> 0 <= c ->
  forall F : set_system (IM m K), UltraFilter F ->
    F (@flat_compactness_integral_set R h2 n m K c) ->
  forall e : R, 0 < e -> exists x : IM m K, F (ball x e).
Proof.
move=> hR hc F hU hFA e he.
have hP : ProperFilter F := @ultra_proper _ F hU.
have [q [coef [B [eta [heta hB hcl]]]]] :=
  @flat_compactness_coefficients m K c e hR hc he.
have hBF : F [set z : IM m K | forall j, `|coef (incI m K z) j| <= B].
  apply: filterS hFA=> z [hzI hzc].
  exact: (hB _ (integral_current_normal_supported hzI) hzc).
have [p hp] := @ultrafilter_finite_bounded_limit R (IM m K) q F
  (fun z => coef (incI m K z)) B hU hBF.
have hG := @filterI _ F (@filter_filter _ F hP) _ _ hFA
  (hp _ (flat_compactness_half_pos heta)).
have [z0 [[hz0I hz0c] hz0p]] := @filter_ex _ F hP _ hG.
exists z0; apply: filterS hG=> z [[hzI hzc] hzp].
have hclose : forall j,
    `|coef (incI m K z0) j - coef (incI m K z) j| < eta.
  by move=> j; exact: (flat_compactness_close (hz0p j) (hzp j)).
have [A [S [eD _ _ hM hint]]] := hcl _ _
  (integral_current_normal_supported hz0I) hz0c
  (integral_current_normal_supported hzI) hzc hclose.
have [hRA hRS] := hint hz0I hzI.
have hD : IFlat m K (incI m K z0 - incI m K z).
  by exists A, S; split; [exact: hRA | split; [exact: hRS | exact: eD]].
rewrite ballEmdist /= (integral_flat_current_distance_value hD) -lte_fin.
case: (IntegralFlatSize.laws R h2 n m Full hFull K _ hD)=> _ hlow _.
exact: (le_lt_trans (hlow A S hRA hRS eD) hM).
Qed.

End FlatCompactnessCauchy.
