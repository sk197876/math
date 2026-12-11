(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    2.1 (mr:notation), the space C^1_c(R^k, R^N) of maps g : R^k -> R^N of
    class 1 with compact support, normed by sup im(|g| + |Dg|), and the
    product rule D(φ g) = φ Dg + Dφ · g stated there.

    Class 1 is Federer 3.1.1, p. 210 ([is_norm_class_one_field]), with
    the differential field Dg given explicitly; it is unique by Federer
    3.1.1, p. 209 ([norm_differential_unique]). The support spt g is the
    closure of {y : g(y) ≠ 0} in R^k, Federer 2.5.13, p. 106; |Dg| is the
    norm of Hom(R^k, R^N) of 2.1 (Federer 1.7.9, p. 35). Every C^1_c map
    belongs to K(R^k, R^N), and its differential to
    K(R^k, Hom(R^k, R^N)) (Kolasiński (2026), 3.2). A test map of
    D(R^d, R^d), Federer 4.1.1, p. 344, belongs to C^1_c(R^d, R^d); this
    is used in 4.6 with the product rule. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP HilbertFormCompactness HomInner
  EuclideanHomInnerCharts NormDifferentialUP NormDifferentialLocal
  NormDifferentialLinear NormDifferentialDirectional
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP NormClassOneUP
  NormClassZeroTopology NormRegularity NormRegularityBilinear CompactMaximum
  NormRegularityOperations NormOpenDomainLaws NormDifferentialArithmetic
  FunctionLatticeUP CompactSupportFunctionUP ContinuousVectorFamily
  CompactContinuousVectorFields SmoothFunctionSpaceUP SmoothTestSpaces
  SmoothTestEvaluation.
From DPGPR Require Import DgprHomNorms DgprMainCutoff DgprMainVariation.
From Kolasinski2026 Require Import HsysCompactMaps HsysVariationMeasureUP
  HsysPushSetting HsysPushCutoffs HsysDgpr.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hsys_closure_min]: the closure of A is the smallest
    closed set containing A, Federer 2.2.1 (closure, p. 60). *)
Lemma hsys_closure_min (T : topologicalType) (A C : set T) :
  closed C -> A `<=` C -> closure A `<=` C.
Proof.
move=> hC hAC y hy; have := closureS hAC hy.
by rewrite -(proj1 (closure_id _) hC).
Qed.

Section C1c.
Variable R : realType.
Variables k N : nat.
Local Notation Y := (R_n R k).
Local Notation W := (R_n R N).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hW := (@euclidean_inner_productP R N).
Local Notation heY := (@coordinate_basisP R k).
Local Notation NY := (inner_norm hY).
Local Notation NW := (inner_norm hW).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hNW := (inner_norm_real_norm hW).
Local Notation BH := (hom_inner_productP hY hW heY).
Local Notation NH := (hom_norm hY hW heY).
Local Notation hNH := (inner_norm_real_norm BH).
Local Notation NTY := (real_norm_metric_space hNY).
Local Notation NTW := (real_norm_metric_space hNW).
Local Notation NTH := (real_norm_metric_space hNH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [hsys_C1c]: Kolasiński (2026), 2.1: g ∈ C^1_c(R^k, R^N),
    that is, g is of class 1 on R^k with differential field Dg (Federer
    3.1.1, p. 210) and spt g = Clos {y : g(y) ≠ 0} is compact (Federer
    2.5.13, p. 106). *)
Definition hsys_C1c (g : Y -> W) (Dg : Y -> Hom Y W) : Prop :=
  is_norm_class_one_field NY NW setT g Dg /\
  compact (closure [set y : NTY | g y <> 0]).

(** Source for [hsys_C1c_norm]: Kolasiński (2026), 2.1, the norm
    sup im(|g| + |Dg|) of C^1_c(R^k, R^N), |Dg| being the norm of
    Hom(R^k, R^N) of 2.1 (Federer 1.7.9, p. 35). *)
Definition hsys_C1c_norm (g : Y -> W) (Dg : Y -> Hom Y W) : R :=
  sup [set NW (g y) + NH (Dg y) | y in [set: Y]].

Variables (g : Y -> W) (Dg : Y -> Hom Y W).
Hypothesis hg : hsys_C1c g Dg.

(** Source for [hsys_C1c_continuous]: Federer 3.1.1, p. 210: a map of
    class 1 is continuous. *)
Lemma hsys_C1c_continuous : continuous (g : NTY -> NTW).
Proof.
move=> y; exact: (@norm_class_zero_continuous_at R Y W NY NW hNY hNW setT g y
  (norm_class_one_zero hg.1) (Logic.I : setT y)).
Qed.

(** Source for [hsys_C1c_differential_continuous]: Federer 3.1.1,
    p. 210: Dg is continuous in the operator norm, hence for the norm
    |·| of Hom(R^k, R^N) ([dgpr_hom_norm_le], Federer 1.7.9). *)
Lemma hsys_C1c_differential_continuous : continuous (Dg : NTY -> NTH).
Proof.
move=> a A hA.
have [e he hball] := proj1 (metricType_numDomainType.nbhs_mdistP
  (Dg a : NTH) A) hA.
have hs : 0 < Num.sqrt k%:R + 1 :> R.
  by apply: ltr_wpDl; [exact: sqrtr_ge0 | exact: ltr01].
pose e' := e / (Num.sqrt k%:R + 1).
have he' : 0 < e' by rewrite divr_gt0.
have [r [hr hb]] := norm_class_one_continuity hg.1 (Logic.I : setT a) he'.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP (a : NTY) _)).
exists r => // x hx; apply: hball.
change (NH (Dg a - Dg x) < e).
have hxa : NY (x - a) < r.
  by rewrite (real_seminorm_subtract hNY.1); exact: hx.
have hb' := hb (x - a) Logic.I hxa.
rewrite (addrC a (x - a)) subrK in hb'.
have e1 : NH (Dg a - Dg x) = NH (Dg x - Dg a).
  by rewrite /hom_norm (real_seminorm_subtract hNH.1).
rewrite e1; apply: le_lt_trans (dgpr_hom_norm_le (ltW he') hb') _.
rewrite /e' mulrA ltr_pdivrMr // mulrDr mulr1 [e * _]mulrC.
by rewrite ltrDl.
Qed.

(** Source for [hsys_C1c_differential_zero]: Federer 3.1.1, p. 209: if
    y ∉ spt g, then g vanishes on the open neighbourhood R^k ∖ spt g of
    y, so that Dg(y) = 0 by uniqueness of the differential. *)
Lemma hsys_C1c_differential_zero (y : Y) :
  ~ closure [set z : NTY | g z <> 0] y -> Dg y = 0.
Proof.
move=> hy.
pose O := ~` closure [set z : NTY | g z <> 0].
have hO : open (O : set NTY) by apply: closed_openC; exact: closed_closure.
have hOy : O y by [].
have [e he hball] := proj1 (metricType_numDomainType.nbhs_mdistP (y : NTY) O)
  (open_nbhs_nbhs (conj hO hOy)).
have hint : norm_domain_interior NY O y.
  exists e; split=> // h hh; apply: hball.
  by rewrite /= real_norm_metric_distanceE opprD addNKr
    (real_seminorm_negate hNY.1).
have hg0 x : O x -> g x = 0.
  move=> hx; apply: contrapT => hne; apply: hx; exact: subset_closure.
have hD := norm_class_one_differential hg.1 (Logic.I : setT y).
have hDO := norm_differential_restrict (fun _ _ => Logic.I) hint hD.
have hD0 := @norm_differential_domain_agreement R Y W NY NW hNY O g
  (fun _ => 0) y (Dg y) hg0 hDO.
have hc := @norm_differential_constant R Y W NY NW hNY hNW O y 0 hint.
exact: (norm_differential_unique hNY hNW hD0 hc).
Qed.

(** Source for [hsys_C1c_compact_map]: Kolasiński (2026), 3.2:
    C^1_c(R^k, R^N) ⊆ K(R^k, R^N) (Federer 4.1.5, p. 349). *)
Lemma hsys_C1c_compact_map : hsys_compact_maps hNW g.
Proof.
split; first exact: hsys_C1c_continuous.
by rewrite (@compact_vector_norm_support_identity R NTY _ _ hNW g); exact: hg.2.
Qed.

(** Source for [hsys_C1c_differential_compact_map]: the differential
    of g ∈ C^1_c(R^k, R^N) belongs to K(R^k, Hom(R^k, R^N)): it is
    continuous ([hsys_C1c_differential_continuous]) and vanishes off
    spt g ([hsys_C1c_differential_zero]). *)
Lemma hsys_C1c_differential_compact_map : hsys_compact_maps hNH Dg.
Proof.
split; first exact: hsys_C1c_differential_continuous.
rewrite (@compact_vector_norm_support_identity R NTY _ _ hNH Dg).
apply: (subclosed_compact _ hg.2); first exact: closed_closure.
apply: hsys_closure_min => [|y hy]; first exact: closed_closure.
apply: contrapT => hny; apply: hy; exact: hsys_C1c_differential_zero.
Qed.

(** Source for [hsys_C1c_bounded]: Kolasiński (2026), 2.1: |g| + |Dg|
    is bounded, since |g| and |Dg| belong to K(R^k) (Federer 2.5.13,
    p. 106). *)
Lemma hsys_C1c_bounded : exists c : R, forall y, NW (g y) + NH (Dg y) <= c.
Proof.
have [c1 hc1] := hsys_compact_function_abs_bounded
  (hsys_compact_norm_positive hsys_C1c_compact_map).1.
have [c2 hc2] := hsys_compact_function_abs_bounded
  (hsys_compact_norm_positive hsys_C1c_differential_compact_map).1.
exists (c1 + c2) => y; apply: lerD.
  by apply: le_trans (hc1 y); exact: ler_norm.
by apply: le_trans (hc2 y); exact: ler_norm.
Qed.

(** Source for [hsys_C1c_norm_ub]: Kolasiński (2026), 2.1:
    |g(y)| + |Dg(y)| <= sup im(|g| + |Dg|) for y ∈ R^k. *)
Lemma hsys_C1c_norm_ub (y : Y) : NW (g y) + NH (Dg y) <= hsys_C1c_norm g Dg.
Proof.
have [c hc] := hsys_C1c_bounded.
apply: ub_le_sup; last by exists y.
by exists c => _ [z _ <-]; exact: hc.
Qed.

(** Source for [hsys_C1c_norm_le]: Kolasiński (2026), 2.1: an upper
    bound of |g| + |Dg| bounds sup im(|g| + |Dg|). *)
Lemma hsys_C1c_norm_le (c : R) :
  (forall y, NW (g y) + NH (Dg y) <= c) -> hsys_C1c_norm g Dg <= c.
Proof.
move=> hc; apply: ge_sup; first by exists (NW (g 0) + NH (Dg 0)), 0.
by move=> _ [z _ <-]; exact: hc.
Qed.

(** Source for [hsys_C1c_sup_bound]: Kolasiński (2026), 2.1:
    sup |g| <= sup im(|g| + |Dg|). *)
Lemma hsys_C1c_sup_bound (y : Y) : NW (g y) <= hsys_C1c_norm g Dg.
Proof.
apply: le_trans (hsys_C1c_norm_ub y).
by rewrite lerDl inner_norm_nonnegative.
Qed.

(** Source for [hsys_C1c_sup_differential_bound]: Kolasiński (2026),
    2.1: sup |Dg| <= sup im(|g| + |Dg|). *)
Lemma hsys_C1c_sup_differential_bound (y : Y) :
  NH (Dg y) <= hsys_C1c_norm g Dg.
Proof.
apply: le_trans (hsys_C1c_norm_ub y).
by rewrite lerDr inner_norm_nonnegative.
Qed.

(** Source for [hsys_C1c_ball]: spt g is compact, hence contained in a
    ball U(0, r): g(y) = 0 whenever r <= |y| (Federer 2.5.13, p. 106). *)
Lemma hsys_C1c_ball : exists r : R, 0 < r /\ forall y, r <= NY y -> g y = 0.
Proof.
pose S := closure [set z : NTY | g z <> 0].
have [[y0 hy0]|hS] := pselect (S !=set0); last first.
  exists 1; split=> // y _; apply: contrapT => hne; apply: hS.
  by exists y; apply: subset_closure.
have hN : continuous (fun y : NTY => (NY y : R^o)).
  exact: (@real_norm_metric_norm_continuous R Y NY hNY).
have [m [hm hmax]] := @continuous_compact_maximum R NTY S
  (fun y => NY y) (ex_intro _ y0 hy0) hg.2 hN.
exists (NY m + 1); split.
  by apply: ltr_wpDl; [exact: inner_norm_nonnegative | exact: ltr01].
move=> y hy; apply: contrapT => hne.
have := hmax y (subset_closure hne); rewrite leNgt => /negP; apply.
by apply: lt_le_trans hy; rewrite ltrDl.
Qed.

End C1c.

Section C1cOperations.
Variable R : realType.
Variables k N : nat.
Local Notation Y := (R_n R k).
Local Notation W := (R_n R N).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hW := (@euclidean_inner_productP R N).
Local Notation heY := (@coordinate_basisP R k).
Local Notation NY := (inner_norm hY).
Local Notation NW := (inner_norm hW).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hNW := (inner_norm_real_norm hW).
Local Notation NTY := (real_norm_metric_space hNY).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [hsys_C1c_class_one]: Federer 3.1.1, p. 210, and
    3.1.11, p. 220 ([norm_class_firstP]): class 1 with the field Dg
    is class 1 in the sense of [norm_class]. *)
Lemma hsys_C1c_class_one (g : Y -> W) (Dg : Y -> Hom Y W) :
  is_norm_class_one_field NY NW setT g Dg -> norm_class hNY hNW setT g 1%N.
Proof. by move=> hg; apply/(norm_class_firstP hNY hNW setT g); exists Dg. Qed.

(** Source for [hsys_class_one_field_of_class]: Federer 3.1.1, p. 209
    and p. 210: if g is of class 1 and Dg(y) is a differential of g at
    every y, then Dg is the field of class 1 ([norm_differential_unique]). *)
Lemma hsys_class_one_field_of_class (g : Y -> W) (Dg : Y -> Hom Y W) :
  norm_class hNY hNW setT g 1%N ->
  (forall y, has_norm_differential NY NW setT g y (Dg y)) ->
  is_norm_class_one_field NY NW setT g Dg.
Proof.
move=> hc hD; have [D0 hD0] := (norm_class_firstP hNY hNW setT g).1 hc.
suff -> : Dg = D0 by [].
apply: funext => y; apply: (norm_differential_unique hNY hNW (hD y)).
by have := norm_class_one_differential hD0 (Logic.I : setT y).
Qed.

(** Source for [hsys_C1c_add]: Kolasiński (2026), 2.1: C^1_c(R^k, R^N)
    is closed under addition, with D(g + g') = Dg + Dg' (Federer 3.1.1,
    p. 209); spt(g + g') ⊆ spt g ∪ spt g'. *)
Lemma hsys_C1c_add (g g' : Y -> W) (Dg Dg' : Y -> Hom Y W) :
  hsys_C1c g Dg -> hsys_C1c g' Dg' ->
  hsys_C1c (fun y => g y + g' y) (fun y => Dg y + Dg' y).
Proof.
move=> hg hg'; split.
  apply: hsys_class_one_field_of_class.
    exact: (@norm_class_add R Y W NY NW hNY hNW setT g g' 1%N
      (hsys_C1c_class_one hg.1) (hsys_C1c_class_one hg'.1)).
  move=> y; apply: (norm_differential_add hNW).
    by have := norm_class_one_differential hg.1 (Logic.I : setT y).
  by have := norm_class_one_differential hg'.1 (Logic.I : setT y).
apply: (subclosed_compact _ (compactU hg.2 hg'.2)); first exact: closed_closure.
apply: hsys_closure_min => [|y hy].
  by apply: closedU; exact: closed_closure.
have [h1|h1] := pselect (g y = 0); last by left; exact: subset_closure.
right; apply: subset_closure => h2; apply: hy; by rewrite h1 h2 addr0.
Qed.

(** Source for [hsys_C1c_scale]: Kolasiński (2026), 2.1:
    C^1_c(R^k, R^N) is closed under real multiples, with
    D(c g) = c Dg (Federer 3.1.1, p. 209). *)
Lemma hsys_C1c_scale (c : R) (g : Y -> W) (Dg : Y -> Hom Y W) :
  hsys_C1c g Dg -> hsys_C1c (fun y => c *: g y) (fun y => c *: Dg y).
Proof.
move=> hg; split.
  apply: hsys_class_one_field_of_class.
    exact: (@norm_class_scale R Y W NY NW hNY hNW setT g c 1%N
      (hsys_C1c_class_one hg.1)).
  move=> y; apply: (norm_differential_scale hNY hNW).
  by have := norm_class_one_differential hg.1 (Logic.I : setT y).
apply: (subclosed_compact _ hg.2); first exact: closed_closure.
apply: closureS => y hy hz; apply: hy; by rewrite hz scaler0.
Qed.

(** Source for [hsys_C1c_sub]: Kolasiński (2026), 2.1: g - g' belongs to
    C^1_c(R^k, R^N), with D(g - g') = Dg - Dg'. *)
Lemma hsys_C1c_sub (g g' : Y -> W) (Dg Dg' : Y -> Hom Y W) :
  hsys_C1c g Dg -> hsys_C1c g' Dg' ->
  hsys_C1c (fun y => g y - g' y) (fun y => Dg y - Dg' y).
Proof.
move=> hg hg'; have h := hsys_C1c_add hg (hsys_C1c_scale (-1) hg').
have e1 : (fun y => g y + (-1) *: g' y) = (fun y => g y - g' y).
  by apply: funext => y; rewrite scaleN1r.
have e2 : (fun y => Dg y + (-1) *: Dg' y) = (fun y => Dg y - Dg' y).
  by apply: funext => y; rewrite scaleN1r.
by rewrite e1 e2 in h.
Qed.

(** Source for [hsys_C1c_zero]: Kolasiński (2026), 2.1: 0 belongs to
    C^1_c(R^k, R^N). *)
Lemma hsys_C1c_zero : hsys_C1c (fun _ : Y => (0 : W)) (fun _ => 0).
Proof.
split.
  apply: hsys_class_one_field_of_class.
    exact: (@norm_class_constant R Y W NY NW hNY hNW setT 0 1%N
      (fun y _ => norm_full_domain_interior NY y)).
  move=> y; exact: (@norm_differential_constant R Y W NY NW hNY hNW setT y 0
    (norm_full_domain_interior NY y)).
have -> : closure [set y : NTY | (0 : W) <> 0] = set0.
  by rewrite (_ : [set y : NTY | (0 : W) <> 0] = set0) ?closure0 //;
    apply/seteqP; split=> y //=.
exact: compact0.
Qed.

(** Source for [hsys_product_differential]: Kolasiński (2026), 2.1,
    the differential φ Dg + Dφ · g of the product φ g, where
    Dφ(y) · g(y) is the rank one map of 2.1 (Allard 2.3(4),
    [dgpr_rank_one]). *)
Definition hsys_product_differential (phi : Y -> R) (Dphi : Y -> Hom Y R^o)
    (g : Y -> W) (Dg : Y -> Hom Y W) (y : Y) : Hom Y W :=
  phi y *: Dg y + dgpr_rank_one (Dphi y) (g y).

(** Source for [hsys_C1c_product]: Kolasiński (2026), 2.1:
    D(φ g) = φ Dg + Dφ · g for φ : R^k -> R of class 1 and g of class 1
    (Federer 3.1.11, pp. 220–222, [norm_differential_scalar_product] and
    [norm_class_scalar_product]); if g ∈ C^1_c(R^k, R^N), then
    φ g ∈ C^1_c(R^k, R^N), since spt(φ g) ⊆ spt g. *)
Lemma hsys_C1c_product (phi : Y -> R) (Dphi : Y -> Hom Y R^o)
    (g : Y -> W) (Dg : Y -> Hom Y W) :
  is_norm_class_one_field NY NS setT phi Dphi -> hsys_C1c g Dg ->
  hsys_C1c (fun y => phi y *: g y) (hsys_product_differential phi Dphi g Dg).
Proof.
move=> hphi hg; split.
  apply: hsys_class_one_field_of_class.
    apply: norm_class_scalar_product (hsys_C1c_class_one hg.1).
    by apply/(norm_class_firstP hNY GS setT phi); exists Dphi.
  move=> y.
  have hP := norm_differential_scalar_product hNY hNW
    (norm_class_one_differential hphi (Logic.I : setT y))
    (norm_class_one_differential hg.1 (Logic.I : setT y)).
  suff <- : scalar_vector_product_linear_term (phi y) (g y) (Dphi y) (Dg y) =
      hsys_product_differential phi Dphi g Dg y by [].
  apply: hom_ext => v.
  rewrite /scalar_vector_product_linear_term /hsys_product_differential.
  by rewrite !hom_addE hom_compE dgpr_rank_oneE addrC.
apply: (subclosed_compact _ hg.2); first exact: closed_closure.
apply: closureS => y hy hz; apply: hy; by rewrite hz scaler0.
Qed.

(** Source for [hsys_product_support]: spt(φ g) ⊆ spt φ, Federer
    2.5.13, p. 106. Used in 4.6 with spt φ ⊆ U(a, s). *)
Lemma hsys_product_support (phi : Y -> R) (g : Y -> W) :
  closure [set y : NTY | phi y *: g y <> 0] `<=`
    closure [set y : NTY | phi y <> 0].
Proof. by apply: closureS => y hy hz; apply: hy; rewrite hz scale0r. Qed.

End C1cOperations.

Section TestMaps.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation BX := (@euclidean_inner_productP R d).
Local Notation NX := (inner_norm BX).
Local Notation hNX := (inner_norm_real_norm BX).
Local Notation hE := (hsys_smooth_laws R d).
Local Notation DT := (smooth_test_space hE).
Local Notation tv := (smooth_test_value hE).

(** Source for [hsys_test_C1c]: Federer 4.1.1, p. 344: every
    g ∈ D(R^d, R^d) is of class ∞ with compact support; hence there is a
    differential field Dg with g ∈ C^1_c(R^d, R^d) (Kolasiński (2026),
    2.1), and Dg is the differential of g at every point. Used in 4.6. *)
Lemma hsys_test_C1c (g : DT) :
  exists Dg : X -> Hom X X, hsys_C1c (tv g) Dg /\
    forall x, has_norm_differential NX NX setT (tv g) x (Dg x).
Proof.
have [D0 hD0] := (norm_class_firstP hNX hNX setT (tv g)).1
  (smooth_test_value_smooth hE g 1%N).
exists D0; split; last first.
  by move=> x; by have := norm_class_one_differential hD0 (Logic.I : setT x).
split=> //.
have hK := (dgpr_test_norm_compact g).1.2.
by rewrite (@compact_vector_norm_support_identity R
  (real_norm_metric_space hNX) _ _ hNX (tv g)) in hK.
Qed.

End TestMaps.
