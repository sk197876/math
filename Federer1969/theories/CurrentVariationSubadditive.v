(** Federer (1969), 4.1.5, p. 349, and 4.1.7, p. 358: subadditivity of
    mass and of variation measures, ||S + T|| <= ||S|| + ||T||.  In
    4.1.5 Federer defines "||S||(f) = sup{S(phi) : phi in D(U, Y) and
    ||phi|| <= f} whenever f in K(U)^+", which gives ||S + T||(f) <=
    ||S||(f) + ||T||(f); in 4.1.7 he defines "M(T) = sup{T(phi) : phi
    in D^m(U) and M(phi) <= 1}" and states "If T is representable by
    integration, then M(T) = ||T||(U)."  The inequality itself is not
    displayed in the book; it is used in the second proof of 4.2.14,
    p. 411, where "the representation of T derived in 4.1.18 reduces our
    problem to the case when T = d(L^n /\ eta)".  Formal route: on an
    open set V the variation is the mass of the restriction of the
    current to V (4.1.7), mass is subadditive, and arbitrary sets follow
    from the outer regularity of Radon measures (2.2.5, pp. 62-63). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormBoundedLinearTopology CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassTriangle
  CurrentOpenRestriction CurrentLocalOpenTraceRepresentation
  OpenSubtypeTraceMeasure MeasureImagePullback CurrentSupportMapTopology
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  RadonMeasureUP RadonMeasureBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentMassSubadditive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M T := (@CurrentMass.value R h2 n m U hU T).

(** Source for [current_mass_subadditive]: Federer 4.1.7, p. 358, "M(T)
    = sup{T(phi) : phi in D^m(U) and M(phi) <= 1}": M(S + T) <= M(S) +
    M(T) for all currents S, T, with infinite masses allowed.  The
    finite case is the triangle inequality of the library. *)
Lemma current_mass_subadditive (P Q : C) : (M (P + Q) <= M P + M Q)%E.
Proof.
have hP0 := current_mass_nonnegative P.
have hQ0 := current_mass_nonnegative Q.
have [hP|hP] := boolP (M P < +oo)%E; last first.
  move: hP; rewrite -leNgt leye_eq => /eqP ->.
  have hQN : (M Q != -oo)%E by rewrite -ltNye (lt_le_trans ltNy0 hQ0).
  by rewrite addye // leey.
have [hQ|hQ] := boolP (M Q < +oo)%E; last first.
  move: hQ; rewrite -leNgt leye_eq => /eqP ->.
  have hPN : (M P != -oo)%E by rewrite -ltNye (lt_le_trans ltNy0 hP0).
  by rewrite addey // leey.
exact: (current_finite_mass_triangle hP hQ).
Qed.
End CurrentMassSubadditive.

Section CurrentVariationSubadditive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation rep T := (@is_integration_representable_current R h2 n m U hU T).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m U hU T hT).

(** Source for [current_variation_open_restriction_mass]: Federer 4.1.7,
    p. 358, "If T is representable by integration, then M(T) =
    ||T||(U)", applied to the restriction of T to an open subset W of U,
    whose variation is the trace of ||T|| on W: M(T restricted to W) =
    ||T||(W). *)
Lemma current_variation_open_restriction_mass (W : set X)
    (hW : forall x, W x -> norm_domain_interior NX W x) (hWU : W `<=` U)
    (P : C) (hP : rep P) :
  @CurrentMass.value R h2 n m W hW
    (@current_open_restriction R h2 n m W U hW hU hWU P) =
  mu P hP [set x : UT | W (set_val x)].
Proof.
have hS := @current_local_open_restriction_representable R h2 n m W U hW hU
  hWU P hP.
rewrite (@current_represented_mass_total R h2 n m W hW _ hS).
rewrite (@current_local_open_restriction_variation R h2 n m W U hW hU hWU P hP
  hS).
rewrite /open_subtype_trace_measure /measure_image_pullback.
congr (mu P hP _); apply/seteqP; split=> [_ [x _ <-]|y hy].
  exact: (set_valP x).
have hy' : W (set_val y) := hy.
exists (exist _ (set_val y) (mem_set hy')) => //.
by apply: val_inj.
Qed.

(** Source for [current_variation_open_subadditive]: Federer 4.1.5,
    p. 349, "||S||(f) = sup{S(phi) : phi in D(U, Y) and ||phi|| <= f}":
    ||P + Q||(V) <= ||P||(V) + ||Q||(V) for every open subset V of U,
    by current_variation_open_restriction_mass and the subadditivity of
    the mass of the restrictions. *)
Lemma current_variation_open_subadditive (P Q : C) (hP : rep P)
    (hQ : rep Q) (hPQ : rep (P + Q)) (V : set UT) :
  open V -> (mu (P + Q) hPQ V <= mu P hP V + mu Q hQ V)%E.
Proof.
move=> hV.
have hUo : @open XT U.
  rewrite openE => x hx.
  exact: ((@norm_domain_interior_neighbourhood R X NX hNX U x).1 (hU x hx)).
pose W := set_val @` V.
have hWo : @open XT W := open_subspace_open_image hUo hV.
have hW : forall x, W x -> norm_domain_interior NX W x.
  move=> x hx; apply/(@norm_domain_interior_neighbourhood R X NX hNX W x).
  rewrite openE in hWo; exact: (hWo x hx).
have hWU : W `<=` U by move=> _ [y _ <-]; exact: set_valP.
have hVW : V = [set x : UT | W (set_val x)].
  apply/seteqP; split=> [x hx|x [y hy hyx]]; first by exists x.
  suff -> : x = y by [].
  by apply: val_inj; exact: (esym hyx).
rewrite hVW -!(current_variation_open_restriction_mass hW hWU).
have -> : @current_open_restriction R h2 n m W U hW hU hWU (P + Q) =
    @current_open_restriction R h2 n m W U hW hU hWU P +
    @current_open_restriction R h2 n m W U hW hU hWU Q.
  exact: (linearD (hom_as_linear
    (@current_open_restriction R h2 n m W U hW hU hWU)) P Q).
exact: current_mass_subadditive.
Qed.

(** Source for [current_variation_subadditive]: Federer 4.1.5, p. 349,
    "||S||(f) = sup{S(phi) : phi in D(U, Y) and ||phi|| <= f}", together
    with the outer regularity of the Radon measures ||P||, ||Q|| (2.2.5,
    pp. 62-63): ||P + Q||(A) <= ||P||(A) + ||Q||(A) for every subset A
    of U.  Used in the reduction of 4.2.14, p. 411. *)
Theorem current_variation_subadditive (P Q : C) (hP : rep P) (hQ : rep Q)
    (hPQ : rep (P + Q)) (A : set UT) :
  (mu (P + Q) hPQ A <= mu P hP A + mu Q hQ A)%E.
Proof.
have hmPQ := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU (P + Q) hPQ)).
have hmP := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU P hP)).
have hrP := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU P hP)).
have hmQ := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU Q hQ)).
have hrQ := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU Q hQ)).
have hP0 := measure_nonnegative hmP A.
have hQ0 := measure_nonnegative hmQ A.
have [hPA|hPA] := boolP (mu P hP A < +oo)%E; last first.
  move: hPA; rewrite -leNgt leye_eq => /eqP ->.
  have hQN : (mu Q hQ A != -oo)%E by rewrite -ltNye (lt_le_trans ltNy0 hQ0).
  by rewrite addye // leey.
have [hQA|hQA] := boolP (mu Q hQ A < +oo)%E; last first.
  move: hQA; rewrite -leNgt leye_eq => /eqP ->.
  have hPN : (mu P hP A != -oo)%E by rewrite -ltNye (lt_le_trans ltNy0 hP0).
  by rewrite addey // leey.
apply/lee_addgt0Pr => e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 // ltr0n.
have hfP : mu P hP A \is a fin_num by rewrite ge0_fin_numE.
have hfQ : mu Q hQ A \is a fin_num by rewrite ge0_fin_numE.
have hltP : (mu P hP A < mu P hP A + (e / 2)%:E)%E.
  by rewrite -{1}[mu P hP A]adde0 lteD2lE // lte_fin.
have hltQ : (mu Q hQ A < mu Q hQ A + (e / 2)%:E)%E.
  by rewrite -{1}[mu Q hQ A]adde0 lteD2lE // lte_fin.
have [V1 [hV1 [hAV1 hV1P]]] := radon_outer_strict_approximation hrP hltP.
have [V2 [hV2 [hAV2 hV2Q]]] := radon_outer_strict_approximation hrQ hltQ.
have hAV : A `<=` V1 `&` V2 by move=> x hx; split; [exact: hAV1|exact: hAV2].
apply: le_trans (measure_mono hmPQ hAV) _.
apply: le_trans
  (current_variation_open_subadditive hP hQ hPQ (openI hV1 hV2)) _.
have h1 : (mu P hP (V1 `&` V2) <= mu P hP A + (e / 2)%:E)%E.
  exact: (le_trans (measure_mono hmP (@subIsetl _ V1 V2)) (ltW hV1P)).
have h1' : (mu Q hQ (V1 `&` V2) <= mu Q hQ A + (e / 2)%:E)%E.
  exact: (le_trans (measure_mono hmQ (@subIsetr _ V1 V2)) (ltW hV2Q)).
apply: le_trans (leeD h1 h1') _.
by rewrite addeACA -EFinD -splitr.
Qed.
End CurrentVariationSubadditive.
