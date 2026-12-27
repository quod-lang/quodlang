// The rule of the page and the changes it proposes; playground/check.mjs checks the answer of each before the site is published.
export const TODAY = `enum Client { Standard, Loyal, Partner }

// in percent
fn discount(client: Client) -> int {
  match client { Standard => 0, Loyal => 5, Partner => 10 }
}

fn left(client: Client, amount: int) -> int {
  amount - amount * discount(client) / 100
}

fn shipping(left: int) -> int {
  if left >= 50 { 0 } else { 6 }
}

fn price(client: Client, amount: int) -> int
  requires amount >= 0
  ensures result == left(client, amount)
                  + shipping(left(client, amount))
{
  let rest = left(client, amount);
  return rest + shipping(rest);
}
`;

export const TRIES = [
  { id: "partners", name: "Partners: 10 % → 15 %", from: "Partner => 10", to: "Partner => 15",
    why: "A better discount, and someone pays more. At 55, a partner had 50 left to pay, with free shipping. At 15 % off, 47 is left: under 50, so shipping (6) is added." },
  { id: "shipping", name: "Free shipping from 60, not 50", from: "left >= 50", to: "left >= 60" },
  { id: "loyal", name: "Loyal clients: 5 % → 8 %", from: "Loyal => 5", to: "Loyal => 8" },
  { id: "same", name: "The same rule, written another way", from: "if left >= 50 { 0 } else { 6 }", to: "if left < 50 { 6 } else { 0 }" },
];
