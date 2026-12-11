(** Federer (1969), 5.2.10, p. 545: the iterated Laplacians of r and
    log o r on R^m \ {0}:
      if m is odd, then
        Lap^((m-1)/2) r = (-1)^((m-1)/2) (m-1)! r^(2-m) / (2-m);
      if m is even and m > 2, then
        Lap^((m-2)/2) (log o r)
          = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 r^(2-m) / (2-m).
    Repeated application of Lap r^lambda = lambda (m-2+lambda) r^(lambda-2)
    gives Lap^j r^lambda = c r^(lambda - 2j) with
      c = prod_(i<j) (lambda - 2i) (m - 2 + lambda - 2i).
    The printed constants agree with this product: for m = 2k+1 and
    lambda = 1 the product times 1 - 2k = 2 - m equals (-1)^k (2k)!; for
    m = 2k+2 the coefficient (m-2) prod_(i<k-1) (-2-2i) (m-4-2i) times
    2 - m equals (-1)^k 4^k (k!)^2. For m = 1 the first formula reads
    Lap^0 r = r. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring zify.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP RealExponentialUP
  RealExponentialSealed RealPower LaplacianOperator LaplacianRadialProfile
  LaplacianRadialPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [double_product_reverse]: Federer 5.2.10, p. 545, the
    arithmetic of the constants: prod_(i<k) (2k - 2i) = 2^k k!. *)
Lemma double_product_reverse (R : realType) (k : nat) :
  \prod_(i < k) (2 * k%:R - 2 * i%:R : R) = 2 ^+ k * k`!%:R.
Proof.
rewrite (reindex_inj rev_ord_inj) /=.
rewrite (eq_bigr (fun i : 'I_k => 2 * (i%:R + 1) : R)); last first.
  move=> i _; rewrite natrB ?(ltn_ord i) // -natr1; ring.
elim: k=> [|k IH]; first by rewrite big_ord0 expr0 mul1r.
by rewrite big_ord_recr /= IH factS natrM exprS -natr1; ring.
Qed.

(** Source for [negative_double_product]: Federer 5.2.10, p. 545:
    prod_(i<k) (-2 - 2i) = (-1)^k 2^k k!. *)
Lemma negative_double_product (R : realType) (k : nat) :
  \prod_(i < k) (- 2 - 2 * i%:R : R) = (-1) ^+ k * 2 ^+ k * k`!%:R.
Proof.
elim: k=> [|k IH]; first by rewrite big_ord0 !expr0 !mul1r.
by rewrite big_ord_recr /= IH factS natrM !exprS -natr1; ring.
Qed.

(** Source for [odd_constant_identity]: Federer 5.2.10, p. 545:
    (prod_(i<=k) (1 - 2i)) 2^k k! = (-1)^k (2k)!. *)
Lemma odd_constant_identity (R : realType) (k : nat) :
  (\prod_(i < k.+1) (1 - 2 * i%:R : R)) * (2 ^+ k * k`!%:R)
    = (-1) ^+ k * (k.*2)`!%:R.
Proof.
elim: k=> [|k IH]; first by rewrite big_ord_recr big_ord0 /= !expr0; ring.
have hF : ((k.+1).*2)`!%:R =
    ((k.*2)`!%:R : R) * (2 * k%:R + 1) * (2 * k%:R + 2).
  rewrite doubleS !factS !natrM; set F := (k.*2)`!%:R.
  by rewrite -!natr1 -mul2n natrM; ring.
have hK : (k.+1)`!%:R = (k`!%:R : R) * (k%:R + 1).
  by rewrite factS natrM -natr1 mulrC.
rewrite big_ord_recr /= hF hK exprS (exprS (-1)) -natr1.
transitivity (((\prod_(i < k.+1) (1 - 2 * i%:R)) * (2 ^+ k * k`!%:R))
  * ((1 - 2 * (k%:R + 1)) * (2 * (k%:R + 1))) : R); first by ring.
rewrite IH; ring.
Qed.

(** Source for [odd_pred_double]: Federer 5.2.10, p. 545: an odd m is
    2 ((m-1)/2) + 1. *)
Lemma odd_pred_double (n : nat) : odd n -> n = ((n.-1)./2).*2.+1.
Proof.
case: n=> [//|n] /= hn.
by rewrite -[n in LHS](odd_double_half n) (negbTE hn) add0n.
Qed.

(** Source for [even_sub_two_double]: Federer 5.2.10, p. 545: an even
    m >= 2 is 2 ((m-2)/2) + 2. *)
Lemma even_sub_two_double (n : nat) :
  ~~ odd n -> (2 <= n)%N -> n = ((n - 2)./2).*2.+2.
Proof.
move=> hn h2; have ho : odd (n - 2) = false by rewrite oddB // (negbTE hn).
rewrite -[n in LHS](subnK h2) -[(n - 2)%N in LHS](odd_double_half (n - 2)).
by rewrite ho add0n addn2.
Qed.

(** Source for [odd_constant_nonzero]: Federer 5.2.10, p. 545: the
    denominator 2 - m = 1 - 2k is not zero. *)
Lemma odd_constant_nonzero (R : realType) (k : nat) :
  (2 - (2 * k%:R + 1) : R) = 0 -> False.
Proof.
move=> h; have h2 : ((k.*2)%:R : R) = 1 by rewrite -mul2n natrM; lra.
have h3 : ((k.*2)%:R : R) == 1%:R by rewrite h2 mulr1n.
rewrite eqr_nat in h3; move/eqP: h3=> h4.
by have := odd_double k; rewrite h4.
Qed.

(** Source for [even_constant_nonzero]: Federer 5.2.10, p. 545: the
    denominator 2 - m = -2k is not zero for m = 2k + 2 > 2. *)
Lemma even_constant_nonzero (R : realType) (j : nat) :
  (2 - (2 * j%:R + 4) : R) = 0 -> False.
Proof. by move=> h; have := ler0n R j; lra. Qed.

Section RadialIterated.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ipP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ipP).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation log := (@RealExponential.logarithm R).

(** Source for [power_iteration_constant]: Federer 5.2.10, p. 545, the
    constant c with Lap^j r^lambda = c r^(lambda - 2j). *)
Definition power_iteration_constant (lambda : R) (j : nat) : R :=
  \prod_(i < j) ((lambda - 2 * i%:R) * (m%:R - 2 + lambda - 2 * i%:R)).

(** Source for [power_iterated_laplacian]: Federer 5.2.10, p. 545,
    iteration of Lap r^lambda = lambda (m-2+lambda) r^(lambda-2):
      Lap^j r^lambda = c r^(lambda - 2j). *)
Lemma power_iterated_laplacian (lambda : R) (j : nat) :
  is_iterated_laplacian hR j punctured
    (fun x => (real_power (N x) lambda : R^o))
    (fun x => power_iteration_constant lambda j
      * real_power (N x) (lambda - 2 * j%:R)).
Proof.
elim: j=> [|j IH] /=.
  by move=> x _; rewrite /power_iteration_constant big_ord0 mul1r mulr0 subr0.
apply: (iterated_laplacian_succ IH).
have hL := federer_5_2_10_power m (lambda - 2 * j%:R).
have hS := laplacian_rescale (c := power_iteration_constant lambda j)
  (f' := fun x => (power_iteration_constant lambda j
    * real_power (N x) (lambda - 2 * j%:R) : R^o)) (fun x _ => erefl) hL.
apply: (laplacian_value_agreement _ hS)=> x _.
rewrite /power_iteration_constant big_ord_recr /=.
have hE : lambda - 2 * j.+1%:R = lambda - 2 * j%:R - 2.
  by rewrite -natr1; ring.
by rewrite hE regular_scaleE; ring.
Qed.

(** Source for [federer_5_2_10_odd]: Federer 5.2.10, p. 545: if m is
    odd, then on R^m \ {0}
      Lap^((m-1)/2) r = (-1)^((m-1)/2) (m-1)! r^(2-m) / (2-m). *)
Theorem federer_5_2_10_odd :
  odd m ->
  is_iterated_laplacian hR (m.-1)./2 punctured (fun x => (N x : R^o))
    (fun x => (-1) ^+ (m.-1)./2 * (m.-1)`!%:R
      * real_power (N x) (2 - m%:R) / (2 - m%:R)).
Proof.
move=> hm; have hmk := odd_pred_double hm.
move: hmk; set k := (m.-1)./2=> hmk; clearbody k.
have hmR : m%:R = 2 * k%:R + 1 :> R by rewrite hmk -natr1 -mul2n natrM.
have hm1 : m.-1 = k.*2 by rewrite hmk.
have hne : (2 - m%:R : R) != 0.
  by rewrite hmR; apply/eqP=> h; have := odd_constant_nonzero h.
have h := power_iterated_laplacian 1 k.
apply: (iterated_laplacian_function_agreement _
  (iterated_laplacian_value_agreement _ h)).
  move=> x _; rewrite real_power_one_exponent //.
  exact: inner_norm_nonnegative.
move=> x _.
have hc : power_iteration_constant 1 k * (2 - m%:R) = (-1) ^+ k * (m.-1)`!%:R.
  rewrite /power_iteration_constant big_split /=.
  rewrite [\prod_(i < k) (_ - 2 + 1 - _)](eq_bigr
    (fun i : 'I_k => 2 * k%:R - 2 * i%:R)); last first.
    by move=> i _; rewrite hmR; ring.
  have hp : \prod_(i < k.+1) (1 - 2 * i%:R : R) =
      (\prod_(i < k) (1 - 2 * i%:R)) * (1 - 2 * k%:R).
    by rewrite big_ord_recr.
  rewrite double_product_reverse hm1 -(odd_constant_identity R k) hp hmR.
  ring.
have hx : 1 - 2 * k%:R = 2 - m%:R :> R by rewrite hmR; ring.
by rewrite hx -hc; field.
Qed.

(** Source for [federer_5_2_10_even]: Federer 5.2.10, p. 545: if m is
    even and m > 2, then on R^m \ {0}
      Lap^((m-2)/2) (log o r)
        = (-1)^((m-2)/2) 2^(m-2) [((m-2)/2)!]^2 r^(2-m) / (2-m). *)
Theorem federer_5_2_10_even :
  ~~ odd m -> (2 < m)%N ->
  is_iterated_laplacian hR (m - 2)./2 punctured (fun x => (log (N x) : R^o))
    (fun x => (-1) ^+ (m - 2)./2 * 2 ^+ (m - 2) * ((m - 2)./2)`!%:R ^+ 2
      * real_power (N x) (2 - m%:R) / (2 - m%:R)).
Proof.
move=> hm hm2; have hmk := even_sub_two_double hm (ltnW hm2).
move: hmk; set k := (m - 2)./2=> hmk; clearbody k.
have hk : (0 < k)%N.
  by rewrite lt0n; apply/eqP=> hk0; move: hm2; rewrite hmk hk0.
move: hmk hk; case: k=> [//|j] hmk _.
have hmn : m = (2 * j + 4)%N by rewrite hmk doubleS -mul2n; lia.
have hmR : m%:R = 2 * j%:R + 4 :> R by rewrite hmn natrD natrM.
have hm2' : (m - 2)%N = (j.*2).+2 by rewrite hmn -mul2n; lia.
have hne : (2 - m%:R : R) != 0.
  by rewrite hmR; apply/eqP=> h; have := even_constant_nonzero h.
exists (fun x => (m%:R - 2) * real_power (N x) (-2)); split.
  exact: federer_5_2_10_log.
have h := power_iterated_laplacian (-2) j.
have hS := iterated_laplacian_rescale (c := m%:R - 2)
  (f' := fun x => ((m%:R - 2) * real_power (N x) (-2) : R^o))
  (fun x _ => erefl) h.
apply: (iterated_laplacian_value_agreement _ hS)=> x _.
have hc : (m%:R - 2) * power_iteration_constant (-2) j * (2 - m%:R) =
    (-1) ^+ j.+1 * 2 ^+ (m - 2) * (j.+1)`!%:R ^+ 2.
  rewrite /power_iteration_constant big_split /=.
  rewrite [\prod_(i < j) (_ - 2 + -2 - _)](eq_bigr
    (fun i : 'I_j => 2 * j%:R - 2 * i%:R)); last first.
    by move=> i _; rewrite hmR; ring.
  rewrite double_product_reverse negative_double_product hm2' factS natrM.
  rewrite !exprS -addnn exprD hmR -natr1; ring.
have hx : -2 - 2 * j%:R = 2 - m%:R :> R by rewrite hmR; ring.
by rewrite regular_scaleE hx -hc; field.
Qed.
End RadialIterated.
