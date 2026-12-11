(** Federer (1969), 4.2.19, p. 416, lines 24-30: "Accordingly 2.8.18
    allows us to cover ||R|| almost all of R^n by a sequence of disjoint
    balls B(b_i, r_i) c R^n ~ spt dR, with 4 r_i < delta, for which there
    exist Psi_i in P_m(R^n) and diffeomorphisms f_i [with the local
    properties] ...  We choose a positive integer k for which
    sum_(i = k+1)^oo ||R|| B(b_i, r_i) < (t^-m - 1) M(R)."
    The file proves the finite form used in the proof: for every kappa > 0
    there are finitely many disjoint closed balls B(b_i, r_i), i < N,
    centred in spt R, avoiding spt dR, with 4 r_i < delta, carrying the
    local data of [straightening_local_piece], and with
    sum_(i < N) ||R|| B(b_i, r_i) > M(R) - kappa.  The covering is the
    Vitali relation of 2.8.18 for the finite Borel regular measure ||R||
    ([euclidean_finite_measure_centered_vitali], as in 4.2.15); the
    finite subfamily comes from the countable additivity of ||R||
    (2.1.3(3), p. 55).  It also proves the elementary choice of the
    number t on p. 416. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finmap classical_sets cardinality reals constructive_ereal topology ring
  lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic NormalCurrentsUP
  IntegralCurrentClassesUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws MeasureUP MeasureBasic MeasureSplit
  MeasureFiniteClosure MeasureCountableClosure MeasureCountableAdditivity
  NonnegativeSum BorelRegularMeasureUP TopologicalBorel MetricClosedBalls
  MetricDiameterUP MetricDiameter CoveringRelationUP CenteredBallRelations
  CoveringRelationFineness EuclideanFiniteMeasureVitali VitaliMassObstruction
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityBallMass
  BoundaryRectifiabilityDensityNull PolyhedralStraighteningLocalStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningParameter.
Variable R : realType.

(** Source for [straightening_power_bound]: supporting lemma;
    (1 + c)^k <= 1 + 2^k c for 0 <= c <= 1, used to choose t with
    t^-m - 1 small in Federer 4.2.19, p. 416. *)
Lemma straightening_power_bound (c : R) (k : nat) :
  0 <= c -> c <= 1 -> (1 + c) ^+ k <= 1 + c * 2 ^+ k.
Proof.
move=> hc0 hc1.
suff : (1 + c) ^+ k <= 2 ^+ k /\ (1 + c) ^+ k <= 1 + c * 2 ^+ k by case.
elim: k=> [|k [IH1 IH2]]; first by rewrite !expr0 mulr1; split; lra.
have hX : 0 <= (1 + c) ^+ k by apply: exprn_ge0; lra.
have hY : 0 <= (2 : R) ^+ k by apply: exprn_ge0.
rewrite !exprS; split.
- by clear -hc0 hc1 hX IH1; nra.
- by clear -hc0 hc1 hX IH1 IH2; nra.
Qed.

(** Source for [straightening_parameter]: the choice of t in Federer
    4.2.19, p. 416, "0 < t < 1, t^-1 < 1 + delta": for delta, kappa > 0
    and M >= 0 there is t with 0 < t < 1, t^-1 <= 1 + delta and
    2 (t^-m - 1) M <= kappa / 2 (the printed condition on M(R), in the
    form needed for the final estimate). *)
Lemma straightening_parameter (m : nat) (delta kappa Mt : R) :
  0 < delta -> 0 < kappa -> 0 <= Mt ->
  exists t : R, [/\ 0 < t < 1, t^-1 <= 1 + delta &
    2 * (t ^- m - 1) * Mt <= kappa / 2].
Proof.
move=> hdelta hkappa hMt.
have h2m : 0 < (2 : R) ^+ m by apply: exprn_gt0.
have hden : 0 < 4 * 2 ^+ m * (Mt + 1) by rewrite !mulr_gt0 //; lra.
pose c := Num.min 1 (Num.min delta (kappa / (4 * 2 ^+ m * (Mt + 1)))).
have hc0 : 0 < c by rewrite !lt_min ltr01 hdelta divr_gt0.
have hc1 : c <= 1 by rewrite ge_min lexx.
have hcd : c <= delta by rewrite !ge_min lexx orbT.
have hck : c <= kappa / (4 * 2 ^+ m * (Mt + 1)).
  by rewrite !ge_min lexx !orbT.
have h1c : 0 < 1 + c by lra.
exists (1 + c)^-1; split.
- by rewrite invr_gt0 h1c /= invf_lt1 //; lra.
- by rewrite invrK; lra.
- rewrite exprVn invrK.
  have hP := straightening_power_bound m (ltW hc0) hc1.
  rewrite ler_pdivlMr // in hck.
  have hc2 : 0 <= c * 2 ^+ m by rewrite mulr_ge0 // ltW.
  clear -hP hck hMt hc2 h2m; nra.
Qed.
End PolyhedralStraighteningParameter.

Section PolyhedralStraighteningFamily.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Variable T : C m.
Hypothesis hN : @is_normal_current R h2 n Full hFull m T.
Local Notation hT := hN.1.1.
Local Notation gamma := (@inner_variation R h2 n j T hN).

(** Source for [straightening_closed_ball_measurable]: supporting lemma;
    closed balls are ||R|| measurable, ||R|| being Borel regular
    (2.2.3, p. 61); used for Federer 4.2.19, p. 416. *)
Lemma straightening_closed_ball_measurable (b : IT) (r : R) :
  measure_measurable gamma (metric_closed_ball b r).
Proof.
apply: (borel_regular_borel_measurable (inner_variation_measure hN)
  (inner_variation_borel_regular hN)).
apply: closed_borel_set.
exact: metric_closed_ball_closed.
Qed.

(** Source for [straightening_finite_family]: Federer 4.2.19, p. 416,
    lines 24-30, in finite form: from the local data at ||R|| almost
    all points, 2.8.18 (p. 152) and 2.1.3(3) (p. 55) give finitely many
    disjoint closed balls B(b_i, r_i), i < N, with 0 < r_i,
    4 r_i < delta, b_i in spt R, B(b_i, r_i) c R^n ~ spt dR, the local
    data of [straightening_local_piece], and
    sum_(i < N) ||R|| B(b_i, r_i) > M(R) - kappa. *)
Lemma straightening_finite_family (t delta kappa : R) (Z : set XT) :
  (gamma (~` Z) = 0)%E ->
  (forall b, Z b -> spt m T b /\
    forall rho : R, 0 < rho -> exists r : R, 0 < r < rho /\
      (forall x, NX (x - b) <= r -> ~ spt j (bd j T) x) /\
      straightening_local_data hT t b r) ->
  0 < delta -> 0 < kappa ->
  exists (N : nat) (b : nat -> X) (r : nat -> R) (f f' : nat -> X -> X)
    (Psi : nat -> C m),
  [/\ forall i, (i < N)%N -> [/\ 0 < r i, 4 * r i < delta, spt m T (b i),
      (forall x, NX (x - b i) <= r i -> ~ spt j (bd j T) x) &
      straightening_local_piece hT t (b i) (r i) (f i) (f' i) (Psi i)],
    forall i k, (i < N)%N -> (k < N)%N -> i <> k -> forall x,
      NX (x - b i) <= r i -> r k < NX (x - b k) &
    fine (M m T) - kappa < \sum_(i < N) ball_mass hT (b i) (r i)].
Proof.
move=> hZ0 hZ hdelta hkappa.
have hgm := inner_variation_measure hN.
have hgBR := inner_variation_borel_regular hN.
have hgF := inner_variation_finite hN.
have hMt : M m T = (fine (M m T))%:E.
  rewrite fineK // ge0_fin_numE ?current_mass_nonnegative //.
  by rewrite -(inner_variation_total hN).
pose Crel (b : IT) (S : set IT) := exists r : R, [/\ 0 < r, 4 * r < delta,
  S = metric_closed_ball b r,
  spt m T b /\ (forall x, NX (x - b) <= r -> ~ spt j (bd j T) x) &
  straightening_local_data hT t b r].
have hCV b S : Crel b S -> centered_closed_ball_relation b S.
  by move=> [r [hr _ -> _ _]]; exists r.
have hFine b : Z b -> covering_relation_fine_at Crel b.
  move=> hb; have [hbT hbr] := hZ b hb.
  apply/(covering_relation_fine_iff_small_diameter Crel b).2=> eps heps.
  pose rho := Num.min (delta / 4) (eps / 3).
  have hrho : 0 < rho by rewrite lt_min !divr_gt0.
  have [r [/andP [hr0 hrr] [hbd hdata]]] := hbr rho hrho.
  move: hrr; rewrite lt_min=> /andP [hr1 hr2].
  exists (metric_closed_ball (b : IT) r); split.
    by exists r; split=> //; lra.
  apply: (@le_lt_trans _ _ (r + r)%:E).
    apply: (metric_diameter_least (extended_metric_diameter_specification _)).
    - by rewrite lee_fin; lra.
    - move=> y z hy hz; rewrite lee_fin.
      exact: metric_closed_ball_diameter_bound hy hz.
  by rewrite lte_fin; lra.
have hV := euclidean_finite_measure_centered_vitali hgm hgBR hgF.
have [G [hGC [hGcount [hGdisj hGnull]]]] :=
  @vitali_relation_selection R _ gamma _ hV Crel Z hCV hFine.
have hGmeas S : G S -> measure_measurable gamma (idfun S).
  move=> hS; have [b [_ [r [_ _ -> _ _]]]] := hGC S hS.
  exact: straightening_closed_ball_measurable.
have hUmeas : measure_measurable gamma (\bigcup_(S in G) idfun S) :=
  measure_measurable_countable_union hgm hGcount hGmeas.
have hcomp : gamma (~` \bigcup_(S in G) idfun S) = 0%E.
  apply/eqP; rewrite eq_le measure_nonnegative // andbT.
  have hc : ~` (\bigcup_(S in G) idfun S) `<=`
      (Z `\` \bigcup_(S in G) S) `|` ~` Z.
    by move=> x hx; case: (pselect (Z x))=> hzx; [left|right].
  apply: le_trans (measure_binary_cover hgm hc) _.
  by rewrite hGnull hZ0 adde0.
have hUG : gamma (\bigcup_(S in G) idfun S) = M m T.
  rewrite -(inner_variation_total hN) (hUmeas setT) setTI setTD hcomp.
  by rewrite adde0.
have hdisj S S' : G S -> G S' -> S != S' ->
    forall x, idfun S x -> idfun S' x -> False.
  move=> hS hS' hne x hx hx'.
  have hne' : S <> S' by move=> e; move: hne; rewrite e eqxx.
  have h0 := hGdisj S S' hS hS' hne'.
  have : (S `&` S') x by split.
  by rewrite h0.
have hAdd := @measure_countable_disjoint_additivity R IT _ gamma hgm G idfun
  hGcount hGmeas hdisj.
have [B [hBG hBs]] : exists B : {fset (set IT)},
    (forall S, S \in B -> G S) /\
    ((fine (M m T) - kappa)%:E < \sum_(S <- B) gamma S)%E.
  apply: contrapT=> hno.
  have hle : (nonnegative_sum G gamma <= (fine (M m T) - kappa)%:E)%E.
    apply: nonnegative_sum_least=> B hB; rewrite leNgt; apply/negP=> hlt.
    by apply: hno; exists B.
  move: hle; rewrite -hAdd hUG hMt lee_fin; lra.
pose s := enum_fset B.
pose N := size s.
have hsG i : (i < N)%N -> G (nth set0 s i).
  by move=> hi; apply: hBG; exact: mem_nth.
have hex1 i : exists br : X * R, (i < N)%N ->
    [/\ 0 < br.2, 4 * br.2 < delta,
      nth set0 s i = metric_closed_ball (br.1 : IT) br.2,
      spt m T br.1 /\
        (forall x, NX (x - br.1) <= br.2 -> ~ spt j (bd j T) x) &
      straightening_local_data hT t br.1 br.2].
  case: (ltnP i N)=> hi; last first.
    by exists (0, 0).
  have [b [_ [r [hr hrd hS hbd hdata]]]] := hGC _ (hsG i hi).
  by exists (b, r).
have [br hbr] := choice hex1.
pose b i := (br i).1.
pose r i := (br i).2.
have hex2 i : exists d : (X -> X) * (X -> X) * C m, (i < N)%N ->
    straightening_local_piece hT t (b i) (r i) d.1.1 d.1.2 d.2.
  case: (ltnP i N)=> hi; last first.
    by exists (id, id, 0).
  have [_ _ _ _ [f [f' [Psi hP]]]] := hbr i hi.
  by exists (f, f', Psi).
have [d hd] := choice hex2.
have hSym (z w : X) : NX (z - w) = NX (w - z).
  by rewrite -opprB inner_normN.
exists N, b, r, (fun i => (d i).1.1), (fun i => (d i).1.2),
  (fun i => (d i).2); split.
- move=> i hi; have [hr hrd _ [hbT hbd] _] := hbr i hi.
  by split=> //; exact: hd.
- move=> i k hi hk hik x hx; rewrite ltNge; apply/negP=> hxk.
  have [_ _ hSi _ _] := hbr i hi.
  have [_ _ hSk _ _] := hbr k hk.
  have hne : nth set0 s i <> nth set0 s k.
    move=> e; apply: hik; apply/eqP.
    by rewrite -(nth_uniq set0 hi hk (fset_uniq B)) e.
  have h0 := hGdisj _ _ (hsG i hi) (hsG k hk) hne.
  have : (nth set0 s i `&` nth set0 s k) x.
    rewrite hSi hSk; split.
    + by change (NX (b i - x) <= r i); rewrite hSym.
    + by change (NX (b k - x) <= r k); rewrite hSym.
  by rewrite h0.
- have hsum : (\sum_(S <- B) gamma S =
      \sum_(i < N) (ball_mass hT (b i) (r i))%:E)%E.
    rewrite (big_nth set0) big_mkord.
    apply: eq_bigr=> i _.
    have [_ _ hS _ _] := hbr i (ltn_ord i).
    by rewrite hS; exact: inner_variation_ball.
  by move: hBs; rewrite hsum sumEFin lte_fin.
Qed.
End PolyhedralStraighteningFamily.
