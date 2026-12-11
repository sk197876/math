(** Federer (1969), 4.2.25, p. 420: the decomposition of an integral
    current into indecomposable currents.

    Printed text.  "It may be shown that for every T in I_m(R_n) there
    exists a sequence of indecomposable currents T_i in I_m(R^n) such
    that T = sum_(i=1)^oo T_i and N(T) = sum_(i=1)^oo N(T_i).  A key to
    the proof is the observation: ..."  Federer gives no further
    proof.  The proof formalised here.  Choose a closed ball K with
    spt T c K, so that T in I_(m,K)(R^n) and K is convex.

    (1) If W in I_(m,K)(R^n) and no nonzero part of W in I_(m,K)(R^n)
    is indecomposable, then for every k some nonzero part Q of W in
    I_(m,K)(R^n) has 2^k N(Q) <= N(W): a nonzero part Q is
    decomposable, Q = A + (Q - A); replacing A by P_# A, where P is the
    nearest point map of K, keeps the decomposition and puts it in
    I_(m,K)(R^n) (4.1.14, p. 371); the smaller of P_# A and Q - P_# A
    has normal mass at most N(Q)/2.
    (2) Such W is 0.  For m = 0 by (1) and N(Q) >= 1 for nonzero Q in
    I_0(R^n) (4.1.24, p. 381).  For m > 0 let 0 < x <= 1/2 and
    eps = x^m; the exhaustion of IndecomposableCurrentExhaustion.v with
    the class {Q : N(Q) <= eps} and (1) give W = sum_i R_i,
    N(W) = sum_i N(R_i), R_i in I_(m,K)(R^n), N(R_i) <= eps, whence
    script-F_K(W) <= c N(W) x by the consequence of the observation.
    Letting x tend to 0 gives script-F_K(W) = 0 and W = 0 (4.1.24,
    p. 382).
    (3) The exhaustion of T with the class of indecomposable currents
    leaves a part V of T without nonzero indecomposable parts; V = 0
    by (2). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerConvex
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentMassSealed
  CurrentMassBasic NormalCurrentsUP CurrentNormalMass
  CurrentWeakSequenceLimit NonnegativeSum
  RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentAlgebra IntegralCurrentNegate
  IntegralCurrentMonotone IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatSizeComparison BoundaryRectifiabilityLocalReplacement
  IntegralClosureBall RealPower RealPowerNaturalHausdorff
  BoundaryRectifiabilityIsoperimetric IndecomposableCurrentStatement
  IndecomposableCurrentNormalMass IndecomposableCurrentRetraction
  IndecomposableCurrentArithmetic
  IndecomposableCurrentObservation IndecomposableCurrentConsequence
  IndecomposableCurrentExhaustion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentDecomposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation Weak p u T :=
  (@is_current_weak_sequence_limit R h2 n p Full hFull u T).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation part T Q := (@indecomposable_part R h2 n _ T Q).
Local Notation indecomposable T := (@is_indecomposable_current R h2 n _ T).
Local Notation cst d := (@indecomposable_observation_constant R n d).

(** Source for [indecomposable_zero_current]: 0 is indecomposable in
    the sense of 4.2.25, p. 420, since N(Q) + N(-Q) > 0 = N(0) for
    Q != 0. *)
Lemma indecomposable_zero_current p : indecomposable (0 : C p).
Proof.
split; first exact: indecomposable_integral_zero.
move=> [Q [hQ hQ0 _ e]].
have hpos := indecomposable_normal_mass_gt0 hQ hQ0.
rewrite sub0r indecomposable_normal_mass_negate indecomposable_normal_mass_zero
  (indecomposable_normal_mass_real hQ) -EFinD in e.
have e' : (nm p Q + nm p Q)%:E = (0 : R)%:E by rewrite -e.
have := EFin_inj e'.
lra.
Qed.

Section IndecomposableDecompositionConvex.
Variable K : Index.
Hypothesis hConvex : is_inner_convex (smooth_compact_carrier K).
Hypothesis hNe : smooth_compact_carrier K !=set0.

(** Source for [indecomposable_halving]: step (1) of the proof of the
    decomposition, 4.2.25, p. 420 (see the file header). *)
Lemma indecomposable_halving p (W : C p) :
  Integral p K W ->
  (forall Q, Integral p K Q -> part W Q -> Q <> 0 -> ~ indecomposable Q) ->
  W <> 0 -> forall k, exists Q : C p,
    [/\ Integral p K Q, part W Q, Q <> 0 & 2 ^+ k * nm p Q <= nm p W].
Proof.
move=> hWK hD hW0.
have hW := indecomposable_integral_supported hWK.
elim=> [|k [Q [hQK hWQ hQ0 hk]]].
  exists W; split=> //; first exact: indecomposable_part_self.
  by rewrite expr0 mul1r.
have hQ := indecomposable_integral_supported hQK.
have [A [hQA hA0 hQA0]] := (indecomposable_not_iff hQ).1 (hD Q hQK hWQ hQ0).
have [hPK hQP eP eQP] := indecomposable_convex_part hConvex hNe hQK hQA.
set P := indecomposable_convex_push hConvex hNe A in hPK hQP eP eQP.
have hA : integral p A by case: hQA.
have hP := indecomposable_integral_supported hPK.
have hQmA := indecomposable_integral_sub hQ hA.
have hPpos : 0 < nm p P by rewrite eP; exact: indecomposable_normal_mass_gt0.
have hQPpos : 0 < nm p (Q - P).
  by rewrite eQP; exact: indecomposable_normal_mass_gt0.
have hP0 : P <> 0.
  by move=> e; move: hPpos; rewrite e indecomposable_normal_mass_zero_real ltxx.
have hQP0 : Q - P <> 0.
  move=> e; move: hQPpos.
  by rewrite e indecomposable_normal_mass_zero_real ltxx.
have [_ eQ] := (indecomposable_part_real P hQ).1 hQP.
have hWP := indecomposable_part_trans hW hWQ hQP.
have hQmP := indecomposable_part_complement hQ hQP.
have hWQmP := indecomposable_part_trans hW hWQ hQmP.
have hQmPK : Integral p K (Q - P).
  exact: integral_current_add_supported hQK
    (integral_current_negate_supported hPK).
have h2k : 0 <= 2 ^+ k :> R by apply: exprn_ge0.
case: (lerP (nm p P) (nm p (Q - P)))=> h.
  exists P; split=> //.
  have hle : 2 * nm p P <= nm p Q by lra.
  have e : 2 ^+ k.+1 * nm p P = 2 ^+ k * (2 * nm p P) by rewrite exprS; ring.
  by rewrite e; exact: le_trans (ler_wpM2l h2k hle) hk.
exists (Q - P); split=> //.
have hle : 2 * nm p (Q - P) <= nm p Q by lra.
have e : 2 ^+ k.+1 * nm p (Q - P) = 2 ^+ k * (2 * nm p (Q - P)).
  by rewrite exprS; ring.
by rewrite e; exact: le_trans (ler_wpM2l h2k hle) hk.
Qed.

(** Source for [indecomposable_power_bound]: for t >= 0 there is k with
    t < 2^k, by the archimedean property of R; supporting step (2) of
    the proof of the decomposition, 4.2.25, p. 420. *)
Lemma indecomposable_power_bound (t : R) : 0 <= t -> exists k, t < 2 ^+ k.
Proof.
move=> ht; exists (Num.bound t).
apply: lt_le_trans (archi_boundP ht) _.
rewrite -natrX ler_nat; apply: ltnW.
by apply: ltn_expl.
Qed.

(** Source for [indecomposable_no_part_zero]: step (2) of the proof of
    the decomposition, 4.2.25, p. 420 (see the file header): if no
    nonzero part of W in I_(m,K)(R^n) is indecomposable, then W = 0. *)
Lemma indecomposable_no_part_zero p (W : C p) :
  Integral p K W ->
  (forall Q, Integral p K Q -> part W Q -> Q <> 0 -> ~ indecomposable Q) ->
  W = 0.
Proof.
move=> hWK hD; apply: contrapT=> hW0.
have hW := indecomposable_integral_supported hWK.
have hW0' := indecomposable_normal_mass_ge0 W.
case: p W hWK hD hW0 hW hW0'=> [|j] W hWK hD hW0 hW hW0'.
  have [k hk] := indecomposable_power_bound hW0'.
  have [Q [hQK _ hQ0 hQk]] := indecomposable_halving hWK hD hW0 k.
  apply: hQ0; apply: (indecomposable_zero_degree_gap hQK).
  have hQ := indecomposable_integral_supported hQK.
  rewrite (indecomposable_mass_real hQ) lte_fin.
  change (nm 0%N Q < 1).
  have h2k : 0 < 2 ^+ k :> R by apply: exprn_gt0.
  have := le_lt_trans hQk hk.
  by rewrite -[X in _ < X]mulr1 ltr_pM2l.
have hWF := indecomposable_integral_flat_of hWK.
set F := Size j.+1 K W hWF.
have hF0 : 0 <= F := integral_flat_size_nonnegative
  (IntegralFlatSize.laws R h2 n j.+1 Full hFull K W hWF).
have hc0 : 0 <= cst j.+1.
  rewrite /indecomposable_observation_constant; apply: mulr_ge0=> //.
  exact: exprn_ge0 (@indecomposable_constant_ge0 R n j.+1).
set a := cst j.+1 * nm j.+1 W.
have ha : 0 <= a by apply: mulr_ge0.
have hbound : forall x, 0 < x -> x <= 1 / 2 -> F <= a * x.
  move=> x hx hx2.
  pose eps := x ^+ j.+1.
  have heps0 : 0 <= eps by apply: exprn_ge0; exact: ltW.
  have heps : 0 < eps by apply: exprn_gt0.
  have heps1 : eps < 1.
    by rewrite /eps exprn_ilt1 //; [exact: ltW|lra].
  have hG0 : nm j.+1 (0 : C j.+1) <= eps.
    by rewrite indecomposable_normal_mass_zero_real; exact: ltW.
  have [u [V [hu [hVK hWV] hWeak hnoG hser]]] := @indecomposable_exhaustion
    R h2 n j.+1 K (fun Q => nm j.+1 Q <= eps) W hG0 hWK.
  have hV := indecomposable_integral_supported hVK.
  have hV0 : V = 0.
    apply: contrapT=> hV0.
    have hDV : forall Q, Integral j.+1 K Q -> part V Q -> Q <> 0 ->
        ~ indecomposable Q.
      move=> Q hQK hVQ hQ0.
      exact: hD Q hQK (indecomposable_part_trans hW hWV hVQ) hQ0.
    have hVn := indecomposable_normal_mass_ge0 V.
    have hVe : 0 <= nm j.+1 V / eps by apply: divr_ge0=> //; exact: ltW.
    have [k hk] := indecomposable_power_bound hVe.
    have [Q [hQK hVQ hQ0 hQk]] := indecomposable_halving hVK hDV hV0 k.
    apply: hQ0; apply: hnoG hQK hVQ _.
    rewrite ltr_pdivrMr // in hk.
    have h2k : 0 < 2 ^+ k :> R by apply: exprn_gt0.
    have h' := le_lt_trans hQk hk.
    rewrite ltr_pM2l // in h'.
    exact: ltW h'.
  rewrite hV0 subr0 in hWeak.
  have hNs := hser hV0.
  have hcons := @federer_4_2_25_consequence R h2 n j K hConvex W hWF eps hWK
    (ltW heps).
  have eroot : real_power eps (j.+1%:R)^-1 = x.
    rewrite /eps -real_power_natural_exponent; last exact: ltW.
    rewrite real_power_positive_iterate ?ltr0n ?invr_gt0 //; last exact: ltW.
    by rewrite mulfV ?pnatr_eq0 // real_power_one_exponent //; exact: ltW.
  rewrite eroot in hcons.
  rewrite leNgt; apply/negP=> hlt; apply: hcons; last first.
    exists u; split=> //; first by move=> i; case: (hu i).
    move=> i; have [hi hGi] := hu i.
    by rewrite (indecomposable_normal_mass_real
      (indecomposable_integral_supported hi)) lee_fin.
  rewrite (indecomposable_normal_mass_real hW) -!EFinM lte_fin.
  exact: hlt.
have hFz : F <= 0.
  rewrite leNgt; apply/negP=> hFp.
  pose x := Order.min (1 / 2 : R) (F / (2 * (a + 1))).
  have ha1 : 0 < a + 1 by lra.
  have hxp : 0 < x by rewrite lt_min; apply/andP; split=> //;
    apply: divr_gt0=> //; apply: mulr_gt0.
  have hx2 : x <= 1 / 2 by rewrite ge_min lexx.
  have hxF : x <= F / (2 * (a + 1)) by rewrite ge_min lexx orbT.
  have h1 := hbound x hxp hx2.
  have h3 : (a + 1) * x <= F / 2.
    apply: le_trans (ler_wpM2l (ltW ha1) hxF) _.
    have ha1' : a + 1 != 0 by rewrite gt_eqF.
    have e : (a + 1) * (F / (2 * (a + 1))) = F / 2 by field.
    by rewrite e.
  have h4 : a * x <= (a + 1) * x by apply: ler_wpM2r; [exact: ltW|lra].
  have h5 := le_trans h1 (le_trans h4 h3).
  have h6 : F / 2 < F by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
  by have := lt_le_trans h6 h5; rewrite ltxx.
have hFe : F = 0 by apply/eqP; rewrite eq_le hFz hF0.
exact: hW0 (integral_flat_size_definite hWF
  (IntegralFlatSize.laws R h2 n j.+1 Full hFull K W hWF) hFe).
Qed.
End IndecomposableDecompositionConvex.

(** Source for [federer_4_2_25_decomposition]: Federer 4.2.25, p. 420:
    "for every T in I_m(R_n) there exists a sequence of indecomposable
    currents T_i in I_m(R^n) such that T = sum_(i=1)^oo T_i and
    N(T) = sum_(i=1)^oo N(T_i)" ("It may be shown"), for every m, with
    the misprint R_n read as R^n; the proof is in the file header. *)
Theorem federer_4_2_25_decomposition m :
  indecomposable_decomposition_statement h2 n m.
Proof.
move=> T [K0 hT0].
have [c [hc [hK0 _]]] := integral_closure_common_ball K0 K0.
pose K := @closed_ball_index R n 0 c.
have hTK : Integral m K T.
  exact: (@integral_current_compact_monotone R h2 n Full hFull K0 K hK0 m T
    hT0).
have hConvex : is_inner_convex (smooth_compact_carrier K).
  exact: integral_closure_ball_convex.
have hNe : smooth_compact_carrier K !=set0.
  exists 0; change (NX (0 - 0) <= c); by rewrite subr0 inner_norm0.
have [u [V [hu [hVK hTV] hWeak hnoG hser]]] := @indecomposable_exhaustion
  R h2 n m K (fun Q => indecomposable Q) T
  (indecomposable_zero_current m) hTK.
have hV0 : V = 0.
  apply: (indecomposable_no_part_zero hConvex hNe hVK)=> Q hQK hVQ hQ0 hQi.
  exact: hQ0 (hnoG Q hQK hVQ hQi).
rewrite hV0 subr0 in hWeak.
exists u; split=> //; first by move=> i; case: (hu i).
exact: hser hV0.
Qed.
End IndecomposableCurrentDecomposition.
