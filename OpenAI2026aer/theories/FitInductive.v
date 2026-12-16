(** OpenAI (2026), Lemma 7.1. The estimates for one scale and their consequences *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial FitPatchData FitFailedEstimate
  FitAssembly GluedReduction.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInductive.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (a : X n) (U : set (X n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation horizontal := (fun z : X n => (p (z-a) : X m)).
Local Notation vertical := (fun z : X n => (q (z-a) : X l)).
Local Notation fn := (E m -> E l).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Variable Q : nat.
Variable frame : mk2_8_2_projections T p q.
Local Notation data := (@aer_fit_patch_data R m l T p q a U V Q frame).
Local Notation start := (@aer_glued_cylinder R m l U V a Q p q).
Local Notation cyl r := (@aer_cylinder R m l a p q r).
Local Notation bad r := (cyl r `\` @aer_density_stratum R n m U V Q).
Local Notation patch r := (@aer_inward_failed_patch R n m U V T horizontal (bad r)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation height M s j := (M/(s^+j.-1)).
Local Notation radius s := (aer_scale_radius 2 s).
Local Notation accept r s M j := (@aer_fit_accept R m l p q a U V r s (height M s j) j).
Local Notation A s := (B 0 (s/4)).
Local Notation cell s d x :=
  (A s `&` [set z | N m (z-x) < radius s d/16]).
Local Notation region s d x :=
  (A s `&` [set z | N m (z-x) < radius s d]).
Variable h : nat.
Local Notation k0 := h.+2.


(** Source for [aer_fit_inductive]: blueprint ce:fit.
    The number of derivatives is prescribed first. The fit
    at the new scale depends only on the accepted fit at
    the preceding scale. The overlap estimate concerns any
    two fits constructed at comparable scales. *)
Definition aer_fit_inductive :=
  forall J, (6 <= J)%N -> (k0 <= J)%N ->
    exists (j k : nat) (C0 M0 : R), [ /\ (J+4 < j)%N, (m+4 <= j)%N,
      (h.+4 <= j)%N, 0 < C0 & 0 < M0 /\
      forall M, 0 < M <= M0 ->
        exists s0 : R, 0 < s0 /\ forall r s, r = 512*s -> 0 < s <= s0 -> start M r ->
        exists (valid : nat -> X m -> fn -> Prop) (C K : R),
          [ /\ 0 < C, 0 < K,
            (forall x, N m x <= s -> exists f, valid 0%N x f),
            (forall d x f, N m x <= s -> valid d x f -> accept r s M j d x f ->
              exists g, valid d.+1 x g) &
            [ /\ (forall d x f, N m x <= s -> valid d x f ->
                    data r s (radius s d) M C0 j J k x f),
              (forall x f, N m x <= s -> valid 0%N x f -> jet (A s) f k0 s K),
              (forall d x f, A s x -> valid d x f -> minimal (cell s d x) f) &
              forall d i x y f g, (i = d \/ i = d.+1) ->
                N m x <= s -> N m y <= s -> N m (x-y) <= radius s d ->
                valid d x f -> valid i y g ->
                jet (region s d x) (fun z => g z-f z) k0 (radius s d)
                  (C*(radius s d)^+(2*j-1)%N) ] ] ].

(** Source for [aer_fit_tolerance]: blueprint eq:ce:accept.
    Convert the normalised tolerance back to the original
    physical height. *)
Lemma aer_fit_tolerance (M s ell : R) (j : nat) :
  (0 < j)%N -> M*(ell/s)^+j.-1*ell = height M s j*ell^+j.
Proof.
case: j=> [//|j] _ /=.
by rewrite exprMn exprVn exprS; ring.
Qed.

(** Source for [aer_fit_from_induction]: blueprint ce:fit
    and ce:failed. Choose the initial tolerance after fixing
    both sets of estimates, and then choose the cylinder.
    The charge is independent of its radius. *)
Theorem aer_fit_from_induction :
  aer_fit_inductive -> @aer_fit_failed_estimate R m l T p q a U V Q frame ->
  @aer_glued_fitting R m l T p q frame a U V Q h.
Proof.
move=> fits [J0 failed].
pose J := maxn J0 (maxn 6 k0).
have top : (J0 <= J)%N := leq_maxl _ _.
have six : (6 <= J)%N := leq_trans (leq_maxl _ _) (leq_maxr _ _).
have jets : (k0 <= J)%N := leq_trans (leq_maxr _ _) (leq_maxr _ _).
have [j [k [C0 [M0 [jlarge big large cp [mp step]]]]]] := fits J six jets.
have [M1 [positive gap]] := failed J j k C0 top six jlarge big cp.
pose M := Num.min M0 M1.
have pos : 0 < M by rewrite /M lt_min mp positive.
have sm : 0 < M <= M0 by rewrite pos ge_min lexx.
have sm1 : 0 < M <= M1 by rewrite pos ge_min lexx orbT.
have [s0 [sp go]] := step M sm.
have [c [s1 [charge sp1 cut0]]] := gap M sm1.
pose u := Num.min 1 (Num.min s0 s1).
have up : 0 < u by rewrite /u !lt_min ltr01 sp sp1.
exists M, c, u; split=> // r /andP[rp ru] good.
pose s := r/512.
have den : (0:R) < 512 by rewrite ltr0n.
have eqn : r = 512*s by rewrite /s mulrC divfK ?gt_eqF.
have splus : 0 < s by rewrite /s divr_gt0.
have room : 2*s <= r by rewrite eqn ler_pM2r // ler_nat.
have low0 : s <= r by apply: le_trans _ room; rewrite mulr_natl mulr2n lerDl ltW.
have su := le_trans low0 ru.
move: su; rewrite /u !le_min=> /andP[one /andP[low low1]].
have hit0 : 0 < s <= s0 by rewrite splus low.
have hit1 : 0 < s <= s1 by rewrite splus low1.
have [valid [C [K [cp0 kp start0 advance [data0 jet0 minimal0 overlap]]]]] :=
  @go r s eqn hit0 good.
have [a0 [b0 [D [ap bp dp separate]]]] :=
  @cut0 r s eqn hit1 good.
have hp : 0 < height M s j by rewrite divr_gt0 // exprn_gt0.
have small : 0 < s <= 1 by rewrite splus one.
have whole := @aer_fit_assembly R m l T p q a U V r s (height M s j) j
  Q a0 b0 c D valid h C K frame rp small room cp0 kp hp start0 advance
  jet0 minimal0 overlap.
have last d y f (ys : N m y <= s) (vf : valid d y f) (fail : ~ accept r s M j d y f) :
    forall w, N m (y-w) < 30*radius s d -> patch r j a0 b0 c D w (radius s d).
  have both := @aer_fit_radius R s splus d.
  apply: (@separate _ _ _ both ys (@data0 d y f ys vf)).
  have [z [support hit near far]] := aer_fit_failure fail.
  exists z; split=> //.
  have jp : (0 < j)%N := leq_trans (ltn0Sn _) large.
  by rewrite aer_fit_tolerance.
have [F [enclosed pair0 all]] := whole last.
exists j, a0, b0, D, F; split=> //; by split.
Qed.
End FitInductive.
