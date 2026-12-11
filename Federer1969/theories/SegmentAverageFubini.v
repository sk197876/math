(** Federer (1969), 5.2.15, pp. 555–556: interchange of the Lebesgue
    integral over R^m with the average over 0 <= t <= 1 in the
    definition of P_nu. For phi continuous with compact support K and
    beta continuous on an open set O containing a compact set C with
    x + t h in C whenever x is in K and 0 <= t <= 1,

      int beta(x) avg_t phi(x - t h) dL^m x
        = int phi(x) avg_t beta(x + t h) dL^m x.

    Both sides are limits of the integrals of the uniform sums of
    2.5.17, p. 111, by the dominated convergence theorem 2.4.9,
    p. 89; the integrals of corresponding terms agree by the
    translation invariance of L^m, 2.7.16, p. 135. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormMetric
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness NormDifferentialUP NormClassOneUP
  NormClassZeroArithmetic NormDifferentialAffineLine
  NormCompactFunctionBound NormClassZeroTotalMeasurable
  CurveArcLength StieltjesSums StieltjesIntegral StieltjesLebesgueInduced
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  RealErrorOrderLimit PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci
  PartialAbsolutePartsGraph PartialDominatedConvergence
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurableRealEmbedding MeasurableGraphEquivalence MeasurableTotalLimits
  MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureAbsoluteSummability
  MeasureBoundedConvergence SummableRealFunctionUP SummableRealArithmetic
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral TopologicalBorel
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  SegmentAverage SegmentAverageFubiniTools.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [segment_cvg_order_limit]: a convergent real sequence
    converges in the order of the extended real line, Federer 2.1.1,
    p. 51; supporting the limits of the integrals in Federer 5.2.15,
    p. 555. *)
Lemma segment_cvg_order_limit (R : realType) (u : nat -> R) (l : R) :
  u @ \oo --> l -> extended_order_limit (fun n => (u n)%:E) l%:E.
Proof.
move=> hu; apply: real_error_extended_order_limit=> e he.
have hb : \oo (u @^-1` ball l e) := (cvg_ballP _ _).1 hu e he.
have [N _ hN] := hb; exists N=> n hn.
by have := hN n hn; rewrite /ball /= distrC.
Qed.

(** Source for [segment_sum_step]: one step of the sums of 2.5.17,
    p. 110, for the identity, Federer 5.2.15, p. 555. *)
Lemma segment_sum_step (R : realType) (T : Type) (r : R -> T -> R)
    (t u t' : R) (rest : seq R) :
  (fun x => stieltjes_sum (fun s => r s x) (fun s : R => s)
    [:: t, u, t' & rest]) =
  (fun x => (t' - t) * r u x +
    stieltjes_sum (fun s => r s x) (fun s : R => s) (t' :: rest)).
Proof. by apply: funext=> x; rewrite stieltjes_sum_cons mulrC. Qed.

Section SegmentAverageFubini.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation NS := (fun s : R^o => `|s|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation L := (real_line_metric R).
Local Notation hId := (@identity_locally_finite_variation R).
Local Notation nc0 := (norm_class_zero NX NS (fun _ => True)).

(** Source for [segment_class_measurable]: continuous functions are
    Lebesgue measurable, Federer 2.3.2, p. 74, and 2.2.3, p. 60;
    supporting the integrands of P_nu in Federer 5.2.15, p. 555. *)
Lemma segment_class_measurable (F : X -> R) :
  nc0 F -> is_measure_measurable_function mu (real_total_integrand F).
Proof.
move=> hF.
have ht := @norm_class_zero_scalar_real_measurable R X NX GX mu hm
  (@euclidean_distribution_measure_open R m) F hF.
have hi := measurable_total_real_embedding hm ht.
apply: (measurable_function_graph_equivalent _ hi)=> x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [segment_dominated_locus]: a pointwise bound as an
    almost-everywhere bound, Federer 2.4.9, p. 89, as used in
    Federer 5.2.15, p. 555. *)
Lemma segment_dominated_locus (F G : X -> R) :
  (forall x, `|F x| <= G x) ->
  measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand F))
    (real_total_integrand G)).
Proof.
move=> hFG.
apply: (measure_almost_everywhere_mono hm (P:=setT) _
  (measure_almost_everywhere_true hm))=> x _.
exists (`|F x|)%:E, (G x)%:E; split.
- exists (F x)%:E; split; first exact/real_total_integrand_graph.
  by rewrite abse_EFin.
- split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: hFG.
Qed.

(** Source for [segment_dominated_summable]: a measurable function
    bounded by a summable function is summable, Federer 2.4.4,
    p. 82; supporting Federer 5.2.15, p. 555. *)
Lemma segment_dominated_summable (F G : X -> R) :
  nc0 F -> summable_real_functions mu G -> (forall x, `|F x| <= G x) ->
  summable_real_functions mu F.
Proof.
move=> hF hG hFG.
exact: (measure_dominated_summable hm (segment_class_measurable hF) hG
  (segment_dominated_locus hFG)).1.
Qed.

(** Source for [segment_sum_class_integral]: finite sums of the form
    of 2.5.17, p. 110, of continuous functions with pairwise equal
    integrals are continuous and have equal integrals, Federer
    2.4.4, p. 82; supporting the sums approximating P_nu in Federer
    5.2.15, p. 555. *)
Lemma segment_sum_class_integral (p q : R -> X -> R) (w : seq R) :
  (forall u, nc0 (p u)) -> (forall u, nc0 (q u)) ->
  (forall u, exists a : R,
    is_measure_integral mu (real_total_integrand (p u)) a%:E /\
    is_measure_integral mu (real_total_integrand (q u)) a%:E) ->
  nc0 (fun x => stieltjes_sum (fun s => p s x) (fun s : R => s) w) /\
  nc0 (fun x => stieltjes_sum (fun s => q s x) (fun s : R => s) w) /\
  exists a : R,
    is_measure_integral mu (real_total_integrand
      (fun x => stieltjes_sum (fun s => p s x) (fun s : R => s) w)) a%:E /\
    is_measure_integral mu (real_total_integrand
      (fun x => stieltjes_sum (fun s => q s x) (fun s : R => s) w)) a%:E.
Proof.
move=> hp hq hpq.
have hz : nc0 (fun _ => 0 : R^o).
  apply: (norm_class_zero_constant GS)=> a _.
  by exists 1; split=> //; exact: ltr01.
have hzi : is_measure_integral mu (real_total_integrand (fun _ : X => 0))
    0%:E.
  have [a [ha _]] := hpq 0.
  have h0 := real_total_integral_scale hm 0 ha.
  rewrite mul0r in h0.
  have -> : (fun _ : X => 0 : R) = (fun x => 0 * p 0 x).
    by apply: funext=> x; rewrite mul0r.
  exact: h0.
have hbase : nc0 (fun _ => 0 : R^o) /\ nc0 (fun _ => 0 : R^o) /\
  exists a : R,
    is_measure_integral mu (real_total_integrand (fun _ : X => 0)) a%:E /\
    is_measure_integral mu (real_total_integrand (fun _ : X => 0)) a%:E.
  by split=> //; split=> //; exists 0; split.
have [n] := ubnP (size w); elim: n w=> // n ih.
case=> [|t [|u [|t' rest]]] hsize; try exact: hbase.
have [h1 [h2 [a [ha1 ha2]]]] := ih (t' :: rest) (leqW (ltnSE hsize)).
have [b [hb1 hb2]] := hpq u.
rewrite !segment_sum_step.
split; first by apply: (norm_class_zero_add GS)=> //;
  exact: (norm_class_zero_scale GS).
split; first by apply: (norm_class_zero_add GS)=> //;
  exact: (norm_class_zero_scale GS).
exists ((t' - t) * b + a); split.
- exact: (real_total_integral_add hm
    (real_total_integral_scale hm (t' - t) hb1) ha1).
- exact: (real_total_integral_add hm
    (real_total_integral_scale hm (t' - t) hb2) ha2).
Qed.

(** Source for [segment_limit_measurable]: a pointwise limit of
    continuous functions is Lebesgue measurable, Federer 2.3.2(6),
    pp. 73–74; supporting the integrands of P_nu in Federer 5.2.15,
    p. 555. *)
Lemma segment_limit_measurable (F : nat -> X -> R) (G : X -> R) :
  (forall n, nc0 (F n)) -> (forall x, (fun n => F n x) @ \oo --> G x) ->
  is_measure_measurable_function mu (real_total_integrand G).
Proof.
move=> hF hl.
have hFm n : is_measure_measurable_function mu
    (partial_function_total (fun x => (F n x : L))).
  exact: (@norm_class_zero_scalar_real_measurable R X NX GX mu hm
    (@euclidean_distribution_measure_open R m) (F n) (hF n)).
have ht := @measurable_total_functions_almost_limit R X L mu hm
  (fun n x => (F n x : L)) (G : X -> L) setT hFm
  (measure_almost_everywhere_true hm) (fun x _ => hl x).
have hi := measurable_total_real_embedding hm ht.
apply: (measurable_function_graph_equivalent _ hi)=> x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [segment_dominated_limit]: the dominated convergence
    theorem of Federer 2.4.9, p. 89, for continuous functions
    converging pointwise, as used in Federer 5.2.15, p. 555. *)
Lemma segment_dominated_limit (F : nat -> X -> R) (G H : X -> R)
    (a : nat -> R) :
  summable_real_functions mu H -> (forall n, nc0 (F n)) ->
  (forall n x, `|F n x| <= H x) ->
  (forall x, (fun n => F n x) @ \oo --> G x) ->
  (forall n, is_measure_integral mu (real_total_integrand (F n)) (a n)%:E) ->
  exists b : R, is_measure_integral mu (real_total_integrand G) b%:E /\
    extended_order_limit (fun n => (a n)%:E) b%:E.
Proof.
move=> hH hF hFH hl ha.
have hconv : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun n => real_total_integrand (F n)) (real_total_integrand G)).
  apply: (measure_almost_everywhere_mono hm (P:=setT) _
    (measure_almost_everywhere_true hm))=> x _.
  exists (fun n => (F n x)%:E), (G x)%:E; split.
    by move=> n; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  exact: segment_cvg_order_limit (hl x).
have [a1 [e1 [b [hi [hb [_ [_ hl1]]]]]]] := measure_bounded_convergence hm
  hH (fun n => segment_class_measurable (hF n))
  (segment_limit_measurable hF hl)
  (fun n => segment_dominated_locus (hFH n)) hconv.
exists b; split=> //.
have -> : (fun n => (a n)%:E) = (fun n => (a1 n)%:E).
  by apply: funext=> n; exact: measure_integral_unique (ha n) (hi n).
exact: hl1.
Qed.

Variables (K C O : set X) (phi beta : X -> R) (h : X).
Hypotheses (hK : @compact NT K) (hC : @compact NT C) (hCO : C `<=` O)
  (hphi : nc0 phi) (hphiK : forall x, ~ K x -> phi x = 0)
  (hbeta : norm_class_zero NX NS O beta)
  (hKC : forall x t, K x -> 0 <= t <= 1 -> C (x + t *: h)).

(** Source for [segment_fubini_left]: the integrand
    beta(x) phi(x - t h) of the left-hand side, Federer 5.2.15,
    p. 555. *)
Definition segment_fubini_left (c : R) (x : X) : R :=
  beta x * phi (x - c *: h).

(** Source for [segment_fubini_right]: the integrand
    beta(x + t h) phi(x) of the right-hand side, Federer 5.2.15,
    p. 555. *)
Definition segment_fubini_right (c : R) (x : X) : R :=
  beta (x + c *: h) * phi x.

Local Notation chi := (@CharacteristicFunction.value R X C).
Local Notation hchi := (@CharacteristicFunction.laws R X C).

(** Source for [segment_fubini_KC]: K lies in C, Federer 5.2.15,
    p. 555. *)
Lemma segment_fubini_KC x : K x -> C x.
Proof.
move=> hx; have := hKC hx (t:=0); rewrite scale0r addr0; apply.
by rewrite lexx ler01.
Qed.

(** Source for [segment_fubini_outside]: phi(x - t h) vanishes for x
    outside C, Federer 5.2.15, p. 555. *)
Lemma segment_fubini_outside x c :
  0 <= c <= 1 -> ~ C x -> phi (x - c *: h) = 0.
Proof.
move=> hc hx; apply: hphiK=> hk; apply: hx.
by have := hKC hk hc; rewrite subrK.
Qed.

(** Source for [segment_fubini_left_class]: continuity of
    beta(x) phi(x - t h), Federer 5.2.15, p. 555. *)
Lemma segment_fubini_left_class c :
  0 <= c <= 1 -> nc0 (segment_fubini_left c).
Proof.
move=> hc.
have hf := segment_class_zero_translate (z := - (c *: h)) hphi.
apply: (segment_cutoff_product_class hf hbeta)=> a ha.
have hnK : ~ K (a - c *: h).
  by move=> hk; apply: ha; apply: hCO; have := hKC hk hc; rewrite subrK.
have [r [hr hrK]] := segment_compact_exterior hK hnK.
exists r; split=> // u hu; apply: hphiK.
by rewrite addrAC; exact: hrK.
Qed.

(** Source for [segment_fubini_right_class]: continuity of
    beta(x + t h) phi(x), Federer 5.2.15, p. 555. *)
Lemma segment_fubini_right_class c :
  0 <= c <= 1 -> nc0 (segment_fubini_right c).
Proof.
move=> hc.
have hg := segment_class_zero_translate (z := c *: h) hbeta.
apply: (segment_cutoff_product_class hphi hg)=> a ha.
have hnK : ~ K a by move=> hk; apply: ha; apply: hCO; exact: hKC hk hc.
have [r [hr hrK]] := segment_compact_exterior hK hnK.
by exists r; split=> // u hu; apply: hphiK; exact: hrK.
Qed.

(** Source for [segment_fubini_chi_ge0]: the characteristic function
    of C is nonnegative, Federer 2.2.14, p. 70. *)
Lemma segment_fubini_chi_ge0 x : 0 <= chi x.
Proof.
have [hx|hx] := pselect (C x).
  by rewrite (characteristic_on_set hchi hx) ler01.
by rewrite (characteristic_off_set hchi hx).
Qed.

(** Source for [segment_fubini_majorant]: the majorant M chi_C is
    summable since L^m(C) < oo, Federer 2.4.9, p. 89, and 5.2.15,
    p. 555. *)
Lemma segment_fubini_majorant (M : R) :
  summable_real_functions mu (fun x => M * chi x).
Proof.
have hCl : @closed NT C := compact_closed (@metric_hausdorff R NT) hC.
have hCm : measure_measurable mu C :=
  euclidean_distribution_measure_borel (closed_borel_set hCl).
have hfin := euclidean_distribution_measure_compact_finite hC.
have hsi := measure_characteristic_integral hm hchi hCm.
have hfn : mu C \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hm C)).
have hss : summable_real_functions mu chi.
  by exists (fine (mu C)); rewrite fineK.
exact: (summable_real_scale hm M hss).
Qed.

(** Source for [segment_fubini_left_limit]: the uniform sums of
    beta(x) phi(x - t h) converge to beta(x) avg_t phi(x - t h),
    Federer 2.5.17, p. 111, and 5.2.15, p. 555. *)
Lemma segment_fubini_left_limit x :
  (fun n => uniform_sums (fun t : R => t)
    (fun t => segment_fubini_left (segment_clamp t) x) 0 1 n) @ \oo -->
  beta x * segment_average (fun t => phi (x - t *: h)).
Proof.
have hreg : segment_regular (fun t => phi (x - t *: h)).
  exists (fun _ => True); split=> //.
  have -> : (fun t => phi (x - t *: h)) = (fun s => phi (x + s *: - h)).
    by apply: funext=> s; rewrite scalerN.
  exact: (norm_class_zero_along_affine_line GX hphi).
have hc := segment_regular_clamp_continuous hreg.
have hcv := uniform_sums_cvg hId
  (f := fun t => phi (x - segment_clamp t *: h)) hc ler01.
have -> : (fun n => uniform_sums (fun t : R => t)
    (fun t => segment_fubini_left (segment_clamp t) x) 0 1 n) =
  (fun n => beta x * uniform_sums (fun t : R => t)
    (fun t => phi (x - segment_clamp t *: h)) 0 1 n).
  by apply: funext=> n; rewrite /uniform_sums -stieltjes_sum_scale.
exact: (cvgM (cvg_cst _) hcv).
Qed.

(** Source for [segment_fubini_right_limit]: the uniform sums of
    beta(x + t h) phi(x) converge to phi(x) avg_t beta(x + t h),
    Federer 2.5.17, p. 111, and 5.2.15, p. 555. *)
Lemma segment_fubini_right_limit y :
  (fun n => uniform_sums (fun t : R => t)
    (fun t => segment_fubini_right (segment_clamp t) y) 0 1 n) @ \oo -->
  phi y * segment_average (fun t => beta (y + t *: h)).
Proof.
have -> : (fun n => uniform_sums (fun t : R => t)
    (fun t => segment_fubini_right (segment_clamp t) y) 0 1 n) =
  (fun n => phi y * uniform_sums (fun t : R => t)
    (fun t => beta (y + segment_clamp t *: h)) 0 1 n).
  apply: funext=> n; rewrite /uniform_sums -stieltjes_sum_scale.
  by congr stieltjes_sum; apply: funext=> t; rewrite mulrC.
have [hy|hy] := pselect (K y); last first.
  rewrite (hphiK hy) mul0r.
  have -> : (fun n => 0 * uniform_sums (fun t : R => t)
      (fun t => beta (y + segment_clamp t *: h)) 0 1 n) = (fun _ => 0).
    by apply: funext=> n; rewrite mul0r.
  exact: cvg_cst.
have hreg : segment_regular (fun t => beta (y + t *: h)).
  exists (fun s => O (y + s *: h)); split.
    by move=> t ht; apply: hCO; exact: hKC hy ht.
  exact: (norm_class_zero_along_affine_line GX hbeta).
have hc := segment_regular_clamp_continuous hreg.
have hcv := uniform_sums_cvg hId
  (f := fun t => beta (y + segment_clamp t *: h)) hc ler01.
exact: (cvgM (cvg_cst _) hcv).
Qed.

Section SegmentFubiniBounds.
Variables (Mb Mp : R).
Hypotheses (hMb0 : 0 <= Mb) (hMp0 : 0 <= Mp)
  (hMb : forall x, C x -> `|beta x| <= Mb)
  (hMp : forall x, `|phi x| <= Mp).


(** Source for [segment_fubini_left_bound]: the integrand
    beta(x) phi(x - t h) is bounded by Mb Mp chi_C(x), Federer
    5.2.15, p. 555. *)
Lemma segment_fubini_left_bound c :
  0 <= c <= 1 -> forall x, `|segment_fubini_left c x| <= Mb * Mp * chi x.
Proof.
move=> hc x; rewrite /segment_fubini_left normrM.
have [hx|hx] := pselect (C x).
  rewrite (characteristic_on_set hchi hx) mulr1.
  exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hMb hx) (hMp _).
rewrite (segment_fubini_outside hc hx) normr0 mulr0.
by rewrite (characteristic_off_set hchi hx) mulr0.
Qed.

(** Source for [segment_fubini_base]: the integrals of
    beta(x) phi(x - t h) and beta(x + t h) phi(x) exist and agree by
    translation invariance, Federer 2.7.16, p. 135, and 5.2.15,
    p. 555. *)
Lemma segment_fubini_base c :
  0 <= c <= 1 -> exists a : R,
    is_measure_integral mu
      (real_total_integrand (segment_fubini_left c)) a%:E /\
    is_measure_integral mu
      (real_total_integrand (segment_fubini_right c)) a%:E.
Proof.
move=> hc.
have [a ha] := segment_dominated_summable (segment_fubini_left_class hc)
  (segment_fubini_majorant (Mb * Mp)) (segment_fubini_left_bound hc).
exists a; split=> //.
have := segment_translation_integral (c *: h) ha.
have -> : (fun y => segment_fubini_left c (c *: h + y)) =
    segment_fubini_right c.
  apply: funext=> y; rewrite /segment_fubini_left /segment_fubini_right.
  by rewrite [c *: h + y]addrC addrK.
by [].
Qed.

(** Source for [segment_fubini_left_sums_bound]: domination of the
    uniform sums of beta(x) phi(x - t h), Federer 5.2.15, p. 555. *)
Lemma segment_fubini_left_sums_bound n x :
  `|uniform_sums (fun t : R => t)
    (fun t => segment_fubini_left (segment_clamp t) x) 0 1 n|
    <= Mb * Mp * chi x.
Proof.
have -> : uniform_sums (fun t : R => t)
    (fun t => segment_fubini_left (segment_clamp t) x) 0 1 n =
  beta x * uniform_sums (fun t : R => t)
    (fun t => phi (x - segment_clamp t *: h)) 0 1 n.
  by rewrite /uniform_sums -stieltjes_sum_scale.
rewrite normrM.
have [hx|hx] := pselect (C x).
  rewrite (characteristic_on_set hchi hx) mulr1.
  apply: ler_pM (normr_ge0 _) (normr_ge0 _) (hMb hx) _.
  by apply: segment_uniform_sums_bound=> t _; exact: hMp.
have hf0 t : `|phi (x - segment_clamp t *: h)| <= 0.
  by rewrite (segment_fubini_outside (segment_clamp_range t) hx) normr0.
have h0 := segment_uniform_sums_bound n (fun t _ => hf0 t).
have h1 := ler_wpM2l (normr_ge0 (beta x)) h0.
rewrite mulr0 in h1.
by rewrite (characteristic_off_set hchi hx) mulr0.
Qed.

(** Source for [segment_fubini_right_sums_bound]: domination of the
    uniform sums of beta(x + t h) phi(x), Federer 5.2.15, p. 555. *)
Lemma segment_fubini_right_sums_bound n y :
  `|uniform_sums (fun t : R => t)
    (fun t => segment_fubini_right (segment_clamp t) y) 0 1 n|
    <= Mb * Mp * chi y.
Proof.
have -> : uniform_sums (fun t : R => t)
    (fun t => segment_fubini_right (segment_clamp t) y) 0 1 n =
  phi y * uniform_sums (fun t : R => t)
    (fun t => beta (y + segment_clamp t *: h)) 0 1 n.
  rewrite /uniform_sums -stieltjes_sum_scale.
  by congr stieltjes_sum; apply: funext=> t; rewrite mulrC.
rewrite normrM.
have [hy|hy] := pselect (K y); last first.
  rewrite (hphiK hy) normr0 mul0r.
  exact: mulr_ge0 (mulr_ge0 hMb0 hMp0) (segment_fubini_chi_ge0 y).
rewrite (characteristic_on_set hchi (segment_fubini_KC hy)) mulr1.
rewrite [Mb * Mp]mulrC.
apply: ler_pM (normr_ge0 _) (normr_ge0 _) (hMp _) _.
apply: segment_uniform_sums_bound=> t _; apply: hMb.
exact: hKC hy (segment_clamp_range t).
Qed.

End SegmentFubiniBounds.

(** Source for [segment_average_fubini]: Federer 5.2.15, pp. 555–556,
    the interchange of the integral over R^m with the average over
    0 <= t <= 1 for P_nu:
    int beta(x) avg_t phi(x - t h) dL^m x
      = int phi(x) avg_t beta(x + t h) dL^m x,
    both integrals existing. *)
Theorem segment_average_fubini : exists a : R,
  is_measure_integral mu (real_total_integrand
    (fun x => beta x * segment_average (fun t => phi (x - t *: h)))) a%:E /\
  is_measure_integral mu (real_total_integrand
    (fun x => phi x * segment_average (fun t => beta (x + t *: h)))) a%:E.
Proof.
have [Mb [hMb0 hMb]] := @norm_class_zero_compact_bounded R X R^o NX NS
  GX GS O C beta hC hCO hbeta.
have [Mp [hMp0 hMpK]] := @norm_class_zero_compact_bounded R X R^o NX NS
  GX GS (fun _ => True) K phi hK (fun _ _ => Logic.I) hphi.
have hMp x : `|phi x| <= Mp.
  have [hx|hx] := pselect (K x); first exact: hMpK.
  by rewrite (hphiK hx) normr0; exact: ltW.
have hb0 := ltW hMb0; have hp0 := ltW hMp0.
have hH := segment_fubini_majorant (Mb * Mp).
have hS n := segment_sum_class_integral
  (p := fun u => segment_fubini_left (segment_clamp u))
  (q := fun u => segment_fubini_right (segment_clamp u))
  (uniform_partition 0 1 n)
  (fun u => segment_fubini_left_class (segment_clamp_range u))
  (fun u => segment_fubini_right_class (segment_clamp_range u))
  (fun u => segment_fubini_base hMb hMp (segment_clamp_range u)).
have [a ha] := choice (fun n => (hS n).2.2).
have [b1 [hb1 hl1]] := segment_dominated_limit hH (fun n => (hS n).1)
  (segment_fubini_left_sums_bound hMb hMp)
  segment_fubini_left_limit (fun n => (ha n).1).
have [b2 [hb2 hl2]] := segment_dominated_limit hH (fun n => (hS n).2.1)
  (segment_fubini_right_sums_bound hb0 hp0 hMb hMp)
  segment_fubini_right_limit (fun n => (ha n).2).
have [hE] := extended_order_limit_unique hl1 hl2.
by exists b1; split=> //; rewrite hE.
Qed.

End SegmentAverageFubini.
