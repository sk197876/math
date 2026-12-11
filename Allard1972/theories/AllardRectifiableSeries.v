(** Allard (1972), 3.5(2), printed p. 432; blueprint al:3.5(2),
    specialised to M = U = R^n.  Positive real multiples of countably many
    rectifiable varifolds, and their nonnegative sum, are expanded into a
    doubly indexed representation.  Canonical coding of pairs reindexes the
    sum without changing its value.  The resulting representation establishes
    rectifiability, the density formula and the tangent formula.  The same
    representation, with integer coefficients, gives the integral case; the
    class IV_k(R^n) of integral varifolds of Allard 3.5 is defined here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasureSplit RadonMeasureUP HausdorffMeasure
  MetricDensities
  NonnegativeSum NonnegativeSumSupport NonnegativeSumProduct NonnegativeSumRestriction NonnegativeSumScale
  NonnegativeSumAdd NumericalSum PartialNumericalSum MeasureUpperIntegralScale RectifiableSetUP
  RectifiableElementary.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold
  AllardRectifiableSum AllardRectifiableTangent AllardRectifiableDensity AllardRectifiableStructure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section PairReindexing.
Variable R : realType.

(** Source for [rectifiable_pair_decode]: blueprint al:3.5(2): the total
    map underlying canonical coding of nat * nat.  Only indices carrying a
    genuine coded pair contribute to the series. Definition. *)
Definition rectifiable_pair_decode (n : nat) : nat * nat := odflt (0%N, 0%N) (@pickle_inv (nat * nat)%type n).

(** Source for [rectifiable_pair_decode_pickle]: canonical coding supports
    the proof of al:3.5(2): at a genuine coded index, the decoded pair is the
    original one, and its code is exactly that index. Supporting lemma. *)
Lemma rectifiable_pair_decode_pickle (n : nat) (p : nat * nat) : @pickle_inv (nat * nat)%type n = Some p -> @pickle (nat * nat)%type p = n.
Proof.
rewrite /pickle_inv; case hD : (@unpickle (nat * nat)%type n) => [q|] //=.
case: eqP => [hp|//] [<-]; exact hp.
Qed.

(** Source for [rectifiable_pair_decode_surjective]: canonical coding of
    nat * nat enumerates every pair. Supporting lemma. *)
Lemma rectifiable_pair_decode_surjective (p : nat * nat) : exists n, rectifiable_pair_decode n = p.
Proof.
exists (@pickle (nat * nat)%type p); by rewrite /rectifiable_pair_decode (@pickleK_inv (nat * nat)%type p).
Qed.

(** Source for [rectifiable_indexed_sum]: blueprint al:3.5(2): a nonnegative
    series indexed by coded pairs, with zero assigned outside the genuine
    codes. Definition. *)
Definition rectifiable_indexed_sum (f : nat * nat -> \bar R) : \bar R :=
  nonnegative_sum [set: nat] (fun n => if @pickle_inv (nat * nat)%type n is Some p then f p else 0%E).

(** Source for [rectifiable_indexed_sum_iterated]: blueprint al:3.5(2):
    interchange of nonnegative summation and canonical coding gives the
    iterated double series.  No finiteness of either series is assumed. *)
Lemma rectifiable_indexed_sum_iterated (f : nat * nat -> \bar R) :
  (forall p, 0 <= f p) ->
  rectifiable_indexed_sum f =
    nonnegative_sum [set: nat] (fun l => nonnegative_sum [set: nat] (fun i => f (l, i))).
Proof.
move=> hf.
pose valid : set nat := [set n | @pickle_inv (nat * nat)%type n <> None].
have hN n : [set: nat] n -> 0 <= if @pickle_inv (nat * nat)%type n is Some p then f p else 0%E.
  case hPn : (@pickle_inv (nat * nat)%type n)=> [p|] //= _; exact: hf.
have hinj n m : valid n -> valid m ->
    rectifiable_pair_decode n = rectifiable_pair_decode m -> n = m.
  case hPn : (@pickle_inv (nat * nat)%type n) => [p|//].
  case hPm : (@pickle_inv (nat * nat)%type m) => [q|//].
  have hpc : @pickle (nat * nat)%type p = n := rectifiable_pair_decode_pickle hPn.
  have hqc : @pickle (nat * nat)%type q = m := rectifiable_pair_decode_pickle hPm.
  move=> hn hm heq.
  have hpq : p = q.
    by move: heq; rewrite /rectifiable_pair_decode hPn hPm.
  by rewrite -hpc -hqc hpq.
have hvalid p : valid (@pickle (nat * nat)%type p) /\ rectifiable_pair_decode (@pickle (nat * nat)%type p) = p.
  split.
  - change ((@pickle_inv (nat * nat)%type (@pickle (nat * nat)%type p) <> None)).
    by rewrite (@pickleK_inv (nat * nat)%type p).
  by rewrite /rectifiable_pair_decode (@pickleK_inv (nat * nat)%type p).
have him : rectifiable_pair_decode @` valid = [set: nat * nat].
  apply/seteqP; split.
  - move=> x hx; exact: Logic.I.
  - move=> x hx; have [hv hd] := hvalid x.
  by exists (@pickle (nat * nat)%type x).
have hNd n : valid n -> 0 <= f (rectifiable_pair_decode n) by move=> _; exact: hf.
have hsum := @nonnegative_sum_injective_image R nat (nat * nat)%type valid
  rectifiable_pair_decode f hinj hNd.
rewrite him in hsum.
have hzero : nonnegative_sum (setT `\` valid) (fun n =>
    if @pickle_inv (nat * nat)%type n is Some p then f p else 0%E) = 0%E.
  apply: nonnegative_sum_zero=> n [hn hnv].
  case hPn : (@pickle_inv (nat * nat)%type n)=> [p|] //.
  exfalso; apply: hnv; change (@pickle_inv (nat * nat)%type n <> None); by rewrite hPn.
have hsplit := @nonnegative_sum_split R nat [set: nat] valid
  (fun n => if @pickle_inv (nat * nat)%type n is Some p then f p else 0%E) hN.
rewrite /rectifiable_indexed_sum hsplit setTI hzero adde0.
rewrite (@nonnegative_sum_ext R nat valid _ (fun n => f (rectifiable_pair_decode n))); last first.
  move=> n; rewrite /rectifiable_pair_decode.
  case hPn : (@pickle_inv (nat * nat)%type n) => [p|] hn; first by [].
  by exfalso; exact: hn hPn.
have hUT : ([set: (nat * nat)%type] : set (nat * nat)%type) = [set: nat] `*` [set: nat].
  by apply/seteqP; split.
rewrite -hsum hUT; exact: nonnegative_sum_product_first (fun p _ => hf p).
Qed.

End PairReindexing.

Section EmptyRectifiableSet.
Variable R : realType.
Variables n k : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).

(** Source for [empty_locally_rectifiable]: Allard 3.5, p. 431: the empty set
    is an allowed summand carrier.  Supplying it fills unused canonical coding
    indices without changing the series of 3.5(2). *)
Lemma empty_locally_rectifiable : @is_locally_rectifiable_set R n k set0.
Proof.
have hHm := @hausdorff_measure_is_measure R RnM k.
split; first exact: measure_measurable_empty.
move=> K hK; rewrite set0I; split.
- split; first exact: hHm.
  exists set0; split; first exact: countably_rectifiable_empty.
  by rewrite /measure_almost_included set0D measure_empty.
- by rewrite (measure_empty hHm); exact: lt0y.
Qed.

(** Source for [empty_set_varifold]: Allard 3.5, p. 431: v(empty), and
    consequently every positive multiple of v(empty), vanishes on every set. *)
Lemma empty_set_varifold (A : set (grassmann_bundle R n k)) :
  set_varifold (@set0 (inner_metric_space (@euclidean_inner_productP R n))) A = 0%E.
Proof.
have hHm := @hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) k.
rewrite /set_varifold.
have -> : set_varifold_preimage (@set0 (inner_metric_space (@euclidean_inner_productP R n))) A = set0.
  by apply/seteqP; split=> x // [[]].
exact: measure_empty hHm.
Qed.

End EmptyRectifiableSet.

Section SeriesDefinitions.
Variable R : realType.
Variables n k : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).

(** Source for [rectifiable_series_coefficient]: blueprint al:3.5(2): the
    coefficient c_l c_{l,i} at a coded pair, with coefficient one at unused
    indices. Definition. *)
Definition rectifiable_series_coefficient (c : nat -> R) (a : nat -> nat -> R) (n : nat) : R :=
  if @pickle_inv (nat * nat)%type n is Some (l, i) then c l * a l i else 1.

(** Source for [rectifiable_series_set]: blueprint al:3.5(2): the rectifiable
    set E_{l,i} at a coded pair, with the empty set at unused indices.
    Definition. *)
Definition rectifiable_series_set (E : nat -> nat -> set RnM) (n : nat) : set RnM :=
  if @pickle_inv (nat * nat)%type n is Some (l, i) then E l i else set0.

(** Source for [rectifiable_series_measure_term]: blueprint al:3.5(2): the
    measure term c_l c_{l,i} v(E_{l,i})(A) in the double representation.
    Definition. *)
Definition rectifiable_series_measure_term (c : nat -> R) (a : nat -> nat -> R) (E : nat -> nat -> set RnM)
    (A : set GB) (p : nat * nat) : \bar R :=
  (c p.1 * a p.1 p.2)%:E * set_varifold (E p.1 p.2) A.

(** Source for [rectifiable_series_density_term]: blueprint al:3.5(2): the
    summand c_l c_{l,i} 1_{E_{l,i}}(x) in the density representation.
    Definition. *)
Definition rectifiable_series_density_term (c : nat -> R) (a : nat -> nat -> R) (E : nat -> nat -> set RnM)
    (x : RnM) (p : nat * nat) : \bar R :=
  if `[< E p.1 p.2 x >] then (c p.1 * a p.1 p.2)%:E else 0%E.

End SeriesDefinitions.

Section SeriesLemmas.
Variable R : realType.
Variables n k : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation HK := (@hausdorff_measure R RnM k).
Local Notation locrect := (@is_locally_rectifiable_set R n k).
Variable c : nat -> R.
Variable a : nat -> nat -> R.
Variable E : nat -> nat -> set RnM.
Hypothesis hc : forall l, (0 < c l)%R.
Hypothesis ha : forall l i, (0 < a l i)%R.
Hypothesis hE : forall l i, locrect (E l i).

(** Source for [rectifiable_series_coefficient_positive]: al:3.5(2): every
    canonical coefficient is positive, including the unused-index fillers. *)
Lemma rectifiable_series_coefficient_positive j : (0 < rectifiable_series_coefficient c a j)%R.
Proof.
rewrite /rectifiable_series_coefficient; case: (@pickle_inv (nat * nat)%type j)=> [[l i]|] //.
exact: mulr_gt0 (hc l) (ha l i).
Qed.

(** Source for [rectifiable_series_set_rectifiable]: al:3.5(2): every set in
    the canonical representation is locally (H^k,k) rectifiable. *)
Lemma rectifiable_series_set_rectifiable j : locrect (rectifiable_series_set E j).
Proof.
rewrite /rectifiable_series_set; case: (@pickle_inv (nat * nat)%type j)=> [[l i]|]; last exact: empty_locally_rectifiable.
exact: hE.
Qed.

(** Source for [rectifiable_series_set_varifold]: al:3.5(2): each canonical
    summand has the characteristic property of v(E). *)
Lemma rectifiable_series_set_varifold j :
  @is_set_varifold R n k (rectifiable_series_set E j)
    (@set_varifold R n k (rectifiable_series_set E j)).
Proof. exact: set_varifold_set_varifold (rectifiable_series_set_rectifiable j). Qed.

(** Source for [rectifiable_series_varifold_expansion]: blueprint al:3.5(2):
    a doubly indexed representation is also a representation over the
    canonical coded indices. *)
Lemma rectifiable_series_varifold_expansion (V : set GB -> \bar R) :
  (forall A, V A = nonnegative_sum [set: nat] (fun l => (c l)%:E *
    nonnegative_sum [set: nat] (fun i => (a l i)%:E * set_varifold (E l i) A)%E)) ->
  forall A, V A = nonnegative_sum [set: nat] (fun j =>
    (rectifiable_series_coefficient c a j)%:E * set_varifold (rectifiable_series_set E j) A)%E.
Proof.
move=> hV A.
have hnonneg p : 0 <= rectifiable_series_measure_term c a E A p.
  apply: mule_ge0; first by rewrite lee_fin; exact: mulr_ge0 (ltW (hc p.1)) (ltW (ha p.1 p.2)).
  exact: (measure_nonnegative (varifold_measure (set_varifold_is_varifold (hE p.1 p.2))) A).
have hterm j : (rectifiable_series_coefficient c a j)%:E *
    set_varifold (rectifiable_series_set E j) A =
    if @pickle_inv (nat * nat)%type j is Some p then rectifiable_series_measure_term c a E A p else 0%E.
  rewrite /rectifiable_series_coefficient /rectifiable_series_set.
  case hPn : (@pickle_inv (nat * nat)%type j)=> [[l i]|] //; by rewrite empty_set_varifold mule0.
rewrite (nonnegative_sum_ext (fun j _ => hterm j)) hV.
have := rectifiable_indexed_sum_iterated hnonneg; rewrite /rectifiable_indexed_sum => ->.
apply: nonnegative_sum_ext=> l _.
have hi i : 0 <= (a l i)%:E * set_varifold (E l i) A.
  apply: mule_ge0; first by rewrite lee_fin; exact: ltW (ha l i).
  exact: (measure_nonnegative (varifold_measure (set_varifold_is_varifold (hE l i))) A).
rewrite -(@nonnegative_sum_scale R nat [set: nat]
  (fun i => (a l i)%:E * set_varifold (E l i) A) (c l) (ltW (hc l)) (fun i _ => hi i)).
apply: nonnegative_sum_ext=> i _.
by rewrite /rectifiable_series_measure_term EFinM muleA.
Qed.

(** Source for [rectifiable_series_density_expansion]: blueprint al:3.5(2):
    the raw nonnegative density of the canonical representation is the sum
    over l of c_l times the raw density of the representation at l. *)
Lemma rectifiable_series_density_expansion x :
  rectifiable_sum_density (rectifiable_series_coefficient c a) (rectifiable_series_set E) x =
    nonnegative_sum [set: nat] (fun l => (c l)%:E * rectifiable_sum_density (a l) (E l) x).
Proof.
have hnonneg p : 0 <= rectifiable_series_density_term c a E x p.
  by rewrite /rectifiable_series_density_term; case: ifP=> _ //; rewrite lee_fin mulr_ge0 ?ltW.
have hterm j : (if `[< rectifiable_series_set E j x >] then
      (rectifiable_series_coefficient c a j)%:E else 0%E) =
    if @pickle_inv (nat * nat)%type j is Some p then rectifiable_series_density_term c a E x p else 0%E.
  rewrite /rectifiable_series_coefficient /rectifiable_series_set.
  case hPn : (@pickle_inv (nat * nat)%type j)=> [[l i]|] //; by rewrite asboolF.
rewrite /rectifiable_sum_density (nonnegative_sum_ext (fun j _ => hterm j)).
have := rectifiable_indexed_sum_iterated hnonneg; rewrite /rectifiable_indexed_sum => ->.
apply: nonnegative_sum_ext=> l _.
have hi i : 0 <= if `[< E l i x >] then (a l i)%:E else 0%E.
  by case: ifP=> _ //; rewrite lee_fin ltW.
rewrite -(@nonnegative_sum_scale R nat [set: nat]
  (fun i => if `[< E l i x >] then (a l i)%:E else 0%E) (c l) (ltW (hc l)) (fun i _ => hi i)).
apply: nonnegative_sum_ext=> i _.
rewrite /rectifiable_series_density_term /=; case: ifP=> _; first by rewrite EFinM.
by rewrite mule0.
Qed.

End SeriesLemmas.

Section PrincipalSeriesTheorem.
Variable R : realType.
Variables n k : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation HK := (@hausdorff_measure R RnM k).
Local Notation NX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation RNM := (real_norm_metric_space NX).
Local Notation tau := (@approximate_tangent_plane R n k).
Local Notation locrect := (@is_locally_rectifiable_set R n k).
Variable c : nat -> R.
Variable Vs : nat -> set GB -> \bar R.
Variable V : set GB -> \bar R.
Hypothesis hc : forall l, (0 < c l)%R.
Hypothesis hVs : forall l, is_rectifiable_varifold (Vs l).

(** Source for [allard_3_5_2]: Allard 3.5(2), printed p. 432; blueprint
    al:3.5(2).  If c_l > 0 and each V_l is rectifiable, and V = sum_l c_l V_l
    is a varifold, then V is rectifiable.  The density of its weight is the
    nonnegative sum of the scaled densities of the weights of the summands,
    for H^k almost every point.  For every l, the approximate tangent plane
    is that of V_l for ||V_l|| almost every point.  The integral case is
    [allard_3_5_2_integral]. *)
Theorem allard_3_5_2 :
  is_varifold V ->
  (forall A, V A = nonnegative_sum [set: nat] (fun l => (c l)%:E * Vs l A)%E) ->
  is_rectifiable_varifold V /\
  measure_almost_everywhere HK [set x | forall y,
    partial_function_graph (@metric_density R RNM k (varifold_weight V)) x y <->
    partial_function_graph (partial_function_numerical_sum [set: nat]
      (fun l => partial_extended_function_scale (c l)
        (@metric_density R RNM k (varifold_weight (Vs l))))) x y] /\
  forall l, measure_almost_everywhere (varifold_weight (Vs l))
    (partial_function_agreement (tau (varifold_weight V)) (tau (varifold_weight (Vs l)))).
Proof.
move=> hV hsum.
have hrep l : exists p : (nat -> R) * (nat -> set RnM),
    (forall i, (0 < p.1 i)%R) /\ (forall i, locrect (p.2 i)) /\
    (forall A, Vs l A = nonnegative_sum [set: nat]
      (fun i => (p.1 i)%:E * set_varifold (p.2 i) A)%E) /\
    varifold_weight (Vs l) = @rectifiable_sum_measure R n k p.1 p.2 /\
    (is_measure (@rectifiable_sum_measure R n k p.1 p.2) /\
      is_radon_measure (@rectifiable_sum_measure R n k p.1 p.2)).
  have [a0 [E0 [ha0 hE0 hS0 hw0 [hm0 hr0]]]] :=
    @rectifiable_weight_representation R n k (Vs l) (hVs l).
  by exists (a0, E0).
pose q l := cid (hrep l).
pose a := fun l => (projT1 (q l)).1.
pose E := fun l => (projT1 (q l)).2.
have hData l := projT2 (q l).
have ha l := (hData l).1.
have hE l := (hData l).2.1.
have hS l := (hData l).2.2.1.
have hW l := (hData l).2.2.2.1.
have hM l := (hData l).2.2.2.2.
pose cs := rectifiable_series_coefficient c a.
pose Es := rectifiable_series_set E.
have hseries A : V A = nonnegative_sum [set: nat] (fun l => (c l)%:E *
    nonnegative_sum [set: nat] (fun i => (a l i)%:E * set_varifold (E l i) A)%E).
  by rewrite hsum; apply: nonnegative_sum_ext=> l _; rewrite (hS l A).
have hcs := @rectifiable_series_coefficient_positive R c a hc ha.
have hEs := @rectifiable_series_set_rectifiable R n k E hE.
have hSv := @rectifiable_series_set_varifold R n k E hE.
have hExpand := @rectifiable_series_varifold_expansion R n k c a E hc ha hE V hseries.
have hVR : is_rectifiable_varifold V.
  split; first exact: hV.
  exists cs, Es, (fun j => @set_varifold R n k (Es j)).
  by split; [exact: hcs | exact: hEs | exact: hSv | exact: hExpand].
have hWeight := @rectifiable_varifold_weight R n k V cs Es
  (fun j => @set_varifold R n k (Es j)) hEs hSv hExpand.
have hWm := allard_3_1 hV.
have hHm := @hausdorff_measure_is_measure R RnM k.
have hm : is_measure (@rectifiable_sum_measure R n k cs Es) by rewrite -hWeight; exact: hWm.1.
have hr : is_radon_measure (@rectifiable_sum_measure R n k cs Es) by rewrite -hWeight; exact: hWm.2.
have hfin (K : set RnM) (hK : compact K) : ((@rectifiable_sum_measure R n k cs Es) K < +oo)%E.
  exact (radon_compact_finite hr hK).
have hDensityV := @rectifiable_sum_density_ae R n k cs Es hcs hEs hfin.
have hDensityL l : measure_almost_everywhere_on HK setT [set x |
    partial_function_graph (@metric_density R RNM k (varifold_weight (Vs l))) x
      (rectifiable_sum_density (a l) (E l) x)].
  have hfinl (K : set RnM) (hK : compact K) :
      (@rectifiable_sum_measure R n k (a l) (E l) K < +oo)%E.
    exact (radon_compact_finite (hM l).2 hK).
  rewrite (hW l).
  exact (@rectifiable_sum_density_ae R n k (a l) (E l) (ha l) (hE l) hfinl).
have hGood : measure_almost_everywhere HK
    ([set x | partial_function_graph
      (@metric_density R RNM k (@rectifiable_sum_measure R n k cs Es)) x
      (rectifiable_sum_density cs Es x)] `&`
      \bigcap_(l in [set: nat]) [set x | partial_function_graph
        (@metric_density R RNM k (varifold_weight (Vs l))) x
          (rectifiable_sum_density (a l) (E l) x)]).
  apply: (measure_almost_everywhere_and hHm).
  - exact: (proj1 (measure_almost_everywhere_on_whole _ _) hDensityV).
  - apply: (measure_almost_everywhere_countable hHm (countableP [set: nat]))=> l _.
    exact: (proj1 (measure_almost_everywhere_on_whole _ _) (hDensityL l)).
have hdensity : measure_almost_everywhere HK [set x | forall y,
    partial_function_graph (@metric_density R RNM k (@rectifiable_sum_measure R n k cs Es)) x y <->
    partial_function_graph (partial_function_numerical_sum [set: nat]
      (fun l => partial_extended_function_scale (c l)
        (@metric_density R RNM k (varifold_weight (Vs l))))) x y].
  apply: (measure_null_subset hHm _ hGood)=> x hNotS hNx; apply: hNotS=> y.
  have hdx := @rectifiable_series_density_expansion R n c a E hc ha x.
  have hv : partial_function_graph (@metric_density R RNM k (@rectifiable_sum_measure R n k cs Es)) x
      (rectifiable_sum_density cs Es x) := hNx.1.
  have hl l : partial_function_graph (@metric_density R RNM k (varifold_weight (Vs l))) x
      (rectifiable_sum_density (a l) (E l) x) := hNx.2 l Logic.I.
  have hraw l : partial_function_graph
      (partial_extended_function_scale (c l) (@metric_density R RNM k (varifold_weight (Vs l)))) x
      ((c l)%:E * rectifiable_sum_density (a l) (E l) x).
    by exists (rectifiable_sum_density (a l) (E l) x); split.
  have hnum : numerical_sum [set: nat]
      (fun l => (c l)%:E * rectifiable_sum_density (a l) (E l) x) =
      Some (rectifiable_sum_density cs Es x).
    rewrite /cs /Es hdx; apply: numerical_sum_nonnegative=> l _.
    apply: mule_ge0; first by rewrite lee_fin; exact: ltW (hc l).
    exact: nonnegative_sum_nonnegative.
  have hright z : partial_function_graph (partial_function_numerical_sum [set: nat]
      (fun l => partial_extended_function_scale (c l)
        (@metric_density R RNM k (varifold_weight (Vs l))))) x z <->
      z = rectifiable_sum_density cs Es x.
    rewrite partial_function_numerical_sum_graph; split.
    - move=> [u [hu hsumN]].
      have huval l : u l = (c l)%:E * rectifiable_sum_density (a l) (E l) x.
        exact: partial_function_single_valued (hu l Logic.I) (hraw l).
      have hu' : u = (fun l => (c l)%:E * rectifiable_sum_density (a l) (E l) x).
        by apply: funext=> l; exact: huval l.
      by rewrite hu' hnum in hsumN; case: hsumN=> ->.
    - move=> hz; exists (fun l => (c l)%:E * rectifiable_sum_density (a l) (E l) x).
      by split=> //; rewrite hnum hz.
  split=> h.
  - have -> : y = rectifiable_sum_density cs Es x := partial_function_single_valued h hv.
    by apply: (proj2 (hright (rectifiable_sum_density cs Es x))).
  - by rewrite ((proj1 (hright y)) h); exact: hv.
have htangent l : measure_almost_everywhere (varifold_weight (Vs l))
    (partial_function_agreement (tau (varifold_weight V)) (tau (varifold_weight (Vs l)))).
  have hGO i : measure_almost_everywhere HK [set x | E l i x ->
      partial_function_agreement (tau (varifold_weight V))
        (tau (measure_restrict HK (E l i))) x].
    pose j := @pickle (nat * nat)%type (l, i).
    have hEj : Es j = E l i.
      by rewrite /j /Es /rectifiable_series_set (@pickleK_inv (nat * nat)%type (l, i)).
    have hout := @rectifiable_sum_tangent_agree R n k cs Es hcs hEs hm hr j.
    rewrite -hWeight hEj in hout.
    by apply/measure_almost_everywhere_on_implication.
  have hGI i : measure_almost_everywhere HK [set x | E l i x ->
      partial_function_agreement (tau (varifold_weight (Vs l)))
        (tau (measure_restrict HK (E l i))) x].
    have hin := @rectifiable_sum_tangent_agree R n k (a l) (E l) (ha l) (hE l)
      (hM l).1 (hM l).2 i.
    rewrite -(hW l) in hin.
    by apply/measure_almost_everywhere_on_implication.
  have hGI' i : measure_almost_everywhere HK [set x | E l i x ->
      partial_function_agreement (tau (varifold_weight V))
        (tau (varifold_weight (Vs l))) x].
    have hNull := measure_null_union hHm (hGO i) (hGI i).
    apply: (measure_null_subset hHm _ hNull)=> x hNotS.
    have hx : E l i x.
      by apply: contrapT=> hn; apply: hNotS=> hx; exfalso; exact: hn hx.
    apply: contrapT=> hNU.
    have ho : partial_function_agreement (tau (varifold_weight V))
        (tau (measure_restrict HK (E l i))) x.
      apply: contrapT=> hn; apply: hNU; apply: or_introl=> hO; apply: hn; exact: hO hx.
    have hi : partial_function_agreement (tau (varifold_weight (Vs l)))
        (tau (measure_restrict HK (E l i))) x.
      apply: contrapT=> hn; apply: hNU; apply: or_intror=> hI; apply: hn; exact: hI hx.
    have hi' : partial_function_agreement (tau (measure_restrict HK (E l i)))
        (tau (varifold_weight (Vs l))) x.
      by case: hi=> z [hz1 hz2]; exists z; split.
    apply: hNotS=> _.
    exact: (@partial_function_agreement_trans _ _ (tau (varifold_weight V))
      (tau (measure_restrict HK (E l i))) (tau (varifold_weight (Vs l))) x (conj ho hi')).
  pose P := partial_function_agreement (tau (varifold_weight V)) (tau (varifold_weight (Vs l))).
  change (varifold_weight (Vs l) (~` P) = 0%E).
  rewrite (hW l) /rectifiable_sum_measure.
  apply: nonnegative_sum_zero=> i _.
  suff h0 : HK (E l i `&` ~` P) = 0%E by rewrite h0 mule0.
  by apply: (measure_null_subset hHm _ (hGI' i))=> x [hx hn] hImp; apply: hn; exact: hImp hx.
split; first exact: hVR.
split; last exact: htangent.
by rewrite hWeight.
Qed.

End PrincipalSeriesTheorem.

Section IntegralVarifolds.
Variable R : realType.
Variables n k : nat.
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation locrect := (@is_locally_rectifiable_set R n k).

(** Source for [is_integral_varifold]: Allard 3.5, p. 431; blueprint al:3.5:
    V ∈ IV_k(R^n) if V ∈ V_k(R^n) and V = Σ_i c_i v(E_i) for positive
    integers c_i and sets E_i as in 3.5. The coefficients are natural
    numbers, cast to R; the summands W_i are characterised as in
    [is_rectifiable_varifold]. Definition. *)
Definition is_integral_varifold (V : set GB -> \bar R) : Prop :=
  is_varifold V /\
  exists (c : nat -> nat) (E : nat -> set RnM) (W : nat -> set GB -> \bar R),
    [/\ forall i, (0 < c i)%N, forall i, locrect (E i),
      forall i, is_set_varifold (E i) (W i) &
      forall A, V A = nonnegative_sum [set: nat] (fun i => (((c i)%:R : R)%:E * W i A)%E)].

(** Source for [integral_varifold_rectifiable]: Allard 3.5, p. 431:
    IV_k(R^n) ⊆ RV_k(R^n), since positive integers are positive numbers. *)
Lemma integral_varifold_rectifiable (V : set GB -> \bar R) :
  is_integral_varifold V -> is_rectifiable_varifold V.
Proof.
move=> [hV [c [E [W [hc hE hW hsum]]]]]; split; first exact: hV.
exists (fun i => (c i)%:R), E, W; split=> //.
by move=> i; rewrite ltr0n.
Qed.

(** Source for [allard_3_5_2_integral]: Allard 3.5(2), printed p. 432;
    blueprint al:3.5(2), integral case. If c_l are positive integers,
    V_l ∈ IV_k(R^n) for each l, and V = Σ_l c_l V_l ∈ V_k(R^n), then
    V ∈ IV_k(R^n). The proof uses the same doubly indexed representation
    V = Σ_{l,i} c_l c_{l,i} v(E_{l,i}) as [allard_3_5_2], whose coefficients
    are positive integers. *)
Theorem allard_3_5_2_integral (c : nat -> nat) (Vs : nat -> set GB -> \bar R)
    (V : set GB -> \bar R) :
  (forall l, (0 < c l)%N) -> (forall l, is_integral_varifold (Vs l)) -> is_varifold V ->
  (forall A, V A = nonnegative_sum [set: nat] (fun l => (((c l)%:R : R)%:E * Vs l A)%E)) ->
  is_integral_varifold V.
Proof.
move=> hc hVs hV hsum.
have hrep l : exists p : (nat -> nat) * (nat -> set RnM),
    (forall i, (0 < p.1 i)%N) /\ (forall i, locrect (p.2 i)) /\
    (forall A, Vs l A = nonnegative_sum [set: nat]
      (fun i => (((p.1 i)%:R : R)%:E * @set_varifold R n k (p.2 i) A)%E)).
  have [_ [a0 [E0 [W0 [ha0 hE0 hW0 hS0]]]]] := hVs l.
  exists (a0, E0); split=> //; split=> // A.
  rewrite hS0; apply: nonnegative_sum_ext=> i _.
  by rewrite (rectifiable_varifold_components hE0 hW0 i).
pose q l := cid (hrep l).
pose a l := (projT1 (q l)).1.
pose E l := (projT1 (q l)).2.
have ha l i : (0 < a l i)%N := (projT2 (q l)).1 i.
have hE l i : locrect (E l i) := (projT2 (q l)).2.1 i.
have hS l : forall A, Vs l A = nonnegative_sum [set: nat]
    (fun i => (((a l i)%:R : R)%:E * @set_varifold R n k (E l i) A)%E) :=
  (projT2 (q l)).2.2.
pose cr l : R := (c l)%:R.
pose ar l i : R := (a l i)%:R.
have hcr l : (0 < cr l)%R by rewrite /cr ltr0n.
have har l i : (0 < ar l i)%R by rewrite /ar ltr0n.
have hseries A : V A = nonnegative_sum [set: nat] (fun l => (cr l)%:E *
    nonnegative_sum [set: nat] (fun i => (ar l i)%:E * @set_varifold R n k (E l i) A)%E).
  by rewrite hsum; apply: nonnegative_sum_ext=> l _; rewrite (hS l A).
have hExpand := @rectifiable_series_varifold_expansion R n k cr ar E hcr har hE V hseries.
split; first exact: hV.
pose cn j := if @pickle_inv (nat * nat)%type j is Some (l, i) then (c l * a l i)%N else 1%N.
exists cn, (rectifiable_series_set E),
  (fun j => @set_varifold R n k (rectifiable_series_set E j)); split.
- move=> j; rewrite /cn; case: (@pickle_inv (nat * nat)%type j)=> [[l i]|] //.
  by rewrite muln_gt0 hc ha.
- exact: (@rectifiable_series_set_rectifiable R n k E hE).
- exact: (@rectifiable_series_set_varifold R n k E hE).
- move=> A; rewrite (hExpand A); apply: nonnegative_sum_ext=> j _.
  rewrite /cn /rectifiable_series_coefficient /cr /ar.
  by case: (@pickle_inv (nat * nat)%type j)=> [[l i]|]; rewrite ?natrM ?mulr1n.
Qed.

End IntegralVarifolds.
